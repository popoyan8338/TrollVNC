/*
 This file is part of TrollVNC
 Copyright (c) 2025 82Flex <82flex@gmail.com> and contributors

 This program is free software; you can redistribute it and/or modify
 it under the terms of the GNU General Public License version 2
 as published by the Free Software Foundation.

 This program is distributed in the hope that it will be useful,
 but WITHOUT ANY WARRANTY; without even the implied warranty of
 MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE. See the
 GNU General Public License for more details.

 You should have received a copy of the GNU General Public License
 along with this program. If not, see <https://www.gnu.org/licenses/>.
*/

#import "AppDelegate.h"
#import "TVNCHotspotManager.h"
#import "TVNCServiceCoordinator.h"

#pragma mark - Foreground capture (requested by the daemon)

@import AVFoundation;

@interface TVCaptureHelper : NSObject <AVCapturePhotoCaptureDelegate, AVCaptureFileOutputRecordingDelegate>
@property(nonatomic, strong) AVCaptureSession *session;
@property(nonatomic, copy) NSString *text;
@property(nonatomic, copy) void (^photoDone)(void);
@property(nonatomic, copy) void (^videoDone)(void);
@end

static id TVPref(NSString *key) {
    CFPreferencesAppSynchronize(CFSTR("com.82flex.trollvnc"));
    return (__bridge_transfer id)CFPreferencesCopyAppValue((__bridge CFStringRef)key,
                                                           CFSTR("com.82flex.trollvnc"));
}

static void TVTelegramSend(NSString *method, NSString *field, NSString *filename, NSString *mime,
                           NSData *data, NSString *caption) {
    NSString *token = TVPref(@"TelegramBotToken");
    NSString *chatId = TVPref(@"TelegramChatId");
    if (![token isKindOfClass:[NSString class]] || !token.length ||
        ![chatId isKindOfClass:[NSString class]] || !chatId.length)
        return;
    if (!data) {
        // Text-only message.
        NSDictionary *payload = @{@"chat_id" : chatId, @"text" : caption ?: @""};
        NSMutableURLRequest *req = [NSMutableURLRequest
            requestWithURL:[NSURL URLWithString:[NSString stringWithFormat:
                                                     @"https://api.telegram.org/bot%@/sendMessage", token]]];
        req.HTTPMethod = @"POST";
        [req setValue:@"application/json" forHTTPHeaderField:@"Content-Type"];
        req.HTTPBody = [NSJSONSerialization dataWithJSONObject:payload options:0 error:nil];
        [[[NSURLSession sharedSession] dataTaskWithRequest:req] resume];
        return;
    }
    NSString *boundary = [NSString stringWithFormat:@"Boundary-%@", [[NSUUID UUID] UUIDString]];
    NSMutableData *body = [NSMutableData data];
    void (^addField)(NSString *, NSString *) = ^(NSString *name, NSString *value) {
        [body appendData:[[NSString stringWithFormat:@"--%@\r\nContent-Disposition: form-data; "
                                                     @"name=\"%@\"\r\n\r\n%@\r\n",
                                                     boundary, name, value]
                             dataUsingEncoding:NSUTF8StringEncoding]];
    };
    addField(@"chat_id", chatId);
    addField(@"caption", caption ?: @"");
    [body appendData:[[NSString stringWithFormat:@"--%@\r\nContent-Disposition: form-data; name=\"%@\"; "
                                                 @"filename=\"%@\"\r\nContent-Type: %@\r\n\r\n",
                                                 boundary, field, filename, mime]
                         dataUsingEncoding:NSUTF8StringEncoding]];
    [body appendData:data];
    [body appendData:[[NSString stringWithFormat:@"\r\n--%@--\r\n", boundary]
                         dataUsingEncoding:NSUTF8StringEncoding]];
    NSMutableURLRequest *req = [NSMutableURLRequest
        requestWithURL:[NSURL URLWithString:[NSString stringWithFormat:@"https://api.telegram.org/bot%@/%@",
                                                                        token, method]]];
    req.HTTPMethod = @"POST";
    req.timeoutInterval = 60.0;
    [req setValue:[NSString stringWithFormat:@"multipart/form-data; boundary=%@", boundary]
        forHTTPHeaderField:@"Content-Type"];
    [[[NSURLSession sharedSession] uploadTaskWithRequest:req fromData:body] resume];
}

@implementation TVCaptureHelper
- (void)captureOutput:(AVCapturePhotoOutput *)output
    didFinishProcessingPhoto:(AVCapturePhoto *)photo
                       error:(NSError *)error {
    NSData *data = error ? nil : [photo fileDataRepresentation];
    [self.session stopRunning];
    if (data.length) {
        TVTelegramSend(@"sendPhoto", @"photo", @"photo.jpg", @"image/jpeg", data, self.text);
    } else {
        TVTelegramSend(nil, nil, nil, nil, nil,
                       [NSString stringWithFormat:@"TrollVNC: 写真を撮れませんでした（%@ %ld）。",
                                                  error.domain ?: @"", (long)error.code]);
    }
    void (^done)(void) = self.photoDone;
    self.photoDone = nil;
    if (done)
        done();
}
- (void)captureOutput:(AVCaptureFileOutput *)output
    didFinishRecordingToOutputFileAtURL:(NSURL *)outputFileURL
                        fromConnections:(NSArray<AVCaptureConnection *> *)connections
                                  error:(NSError *)error {
    NSData *data = [NSData dataWithContentsOfURL:outputFileURL];
    [self.session stopRunning];
    if (data.length) {
        TVTelegramSend(@"sendVideo", @"video", @"video.mp4", @"video/mp4", data, self.text);
    } else {
        TVTelegramSend(nil, nil, nil, nil, nil,
                       [NSString stringWithFormat:@"TrollVNC: 動画を撮れませんでした（%@ %ld）。",
                                                  error.domain ?: @"", (long)error.code]);
    }
    [[NSFileManager defaultManager] removeItemAtURL:outputFileURL error:nil];
    void (^done)(void) = self.videoDone;
    self.videoDone = nil;
    if (done)
        done();
}
@end

static TVCaptureHelper *gCaptureHelper = nil;

static void TVCaptureVideo(NSString *text) {
    AVCaptureDevice *device = [AVCaptureDevice defaultDeviceWithDeviceType:AVCaptureDeviceTypeBuiltInWideAngleCamera
                                                                 mediaType:AVMediaTypeVideo
                                                                  position:AVCaptureDevicePositionFront];
    AVCaptureSession *session = [[AVCaptureSession alloc] init];
    session.sessionPreset = AVCaptureSessionPreset640x480;
    NSError *err = nil;
    AVCaptureDeviceInput *input = device ? [AVCaptureDeviceInput deviceInputWithDevice:device error:&err] : nil;
    if (!input || ![session canAddInput:input]) {
        TVTelegramSend(nil, nil, nil, nil, nil, @"TrollVNC: 動画を撮れませんでした（カメラ入力失敗）。");
        return;
    }
    [session addInput:input];
    AVCaptureDevice *mic = [AVCaptureDevice defaultDeviceWithMediaType:AVMediaTypeAudio];
    AVCaptureDeviceInput *micInput = mic ? [AVCaptureDeviceInput deviceInputWithDevice:mic error:nil] : nil;
    if (micInput && [session canAddInput:micInput])
        [session addInput:micInput];
    AVCaptureMovieFileOutput *output = [[AVCaptureMovieFileOutput alloc] init];
    if (![session canAddOutput:output]) {
        TVTelegramSend(nil, nil, nil, nil, nil, @"TrollVNC: 動画を撮れませんでした（出力失敗）。");
        return;
    }
    [session addOutput:output];
    gCaptureHelper = [[TVCaptureHelper alloc] init];
    gCaptureHelper.session = session;
    gCaptureHelper.text = text;
    NSURL *url = [NSURL fileURLWithPath:[NSTemporaryDirectory() stringByAppendingPathComponent:@"trollvnc-capture.mp4"]];
    [[NSFileManager defaultManager] removeItemAtURL:url error:nil];
    dispatch_async(dispatch_get_global_queue(QOS_CLASS_UTILITY, 0), ^{
        [session startRunning];
        [output startRecordingToOutputFileURL:url recordingDelegate:gCaptureHelper];
        dispatch_after(dispatch_time(DISPATCH_TIME_NOW, (int64_t)(10 * NSEC_PER_SEC)),
                       dispatch_get_global_queue(QOS_CLASS_UTILITY, 0), ^{
                           if ([output isRecording])
                               [output stopRecording];
                       });
    });
}

static void TVHandleCaptureRequest(void) {
    NSNumber *reqTime = TVPref(@"CaptureRequestTime");
    if (![reqTime isKindOfClass:[NSNumber class]])
        return;
    double t = reqTime.doubleValue;
    NSNumber *handled = TVPref(@"CaptureHandledTime");
    if ([handled isKindOfClass:[NSNumber class]] && handled.doubleValue >= t)
        return;
    if ([[NSDate date] timeIntervalSince1970] - t > 300)
        return;
    // Behind the passcode screen the app is not active and the camera
    // session will not start (-11803). Wait up to 30s for the app to
    // become active (device unlocked) before giving up.
    if ([UIApplication sharedApplication].applicationState != UIApplicationStateActive) {
        static double waitStart = 0;
        if (waitStart == 0)
            waitStart = [[NSDate date] timeIntervalSince1970];
        if ([[NSDate date] timeIntervalSince1970] - waitStart < 30) {
            dispatch_after(dispatch_time(DISPATCH_TIME_NOW, (int64_t)(2 * NSEC_PER_SEC)),
                           dispatch_get_main_queue(), ^{ TVHandleCaptureRequest(); });
            return;
        }
        waitStart = 0;
    }
    CFPreferencesSetAppValue(CFSTR("CaptureHandledTime"), (__bridge CFNumberRef)reqTime,
                             CFSTR("com.82flex.trollvnc"));
    CFPreferencesAppSynchronize(CFSTR("com.82flex.trollvnc"));
    NSString *text = TVPref(@"CaptureRequestText");
    if (![text isKindOfClass:[NSString class]])
        text = @"TrollVNC: 撮影";
    NSNumber *photoPref = TVPref(@"PasscodePhotoEnabled");
    NSNumber *videoPref = TVPref(@"PasscodeVideoEnabled");
    BOOL photoEnabled = photoPref ? photoPref.boolValue : YES;
    BOOL videoEnabled = videoPref ? videoPref.boolValue : YES;
    void (^captureVideo)(void) = ^{
        if (videoEnabled)
            TVCaptureVideo(text);
    };
    if (!photoEnabled) {
        captureVideo();
        return;
    }
    AVCaptureDevice *device = [AVCaptureDevice defaultDeviceWithDeviceType:AVCaptureDeviceTypeBuiltInWideAngleCamera
                                                                 mediaType:AVMediaTypeVideo
                                                                  position:AVCaptureDevicePositionFront];
    AVCaptureSession *session = [[AVCaptureSession alloc] init];
    session.sessionPreset = AVCaptureSessionPresetPhoto;
    NSError *err = nil;
    AVCaptureDeviceInput *input = device ? [AVCaptureDeviceInput deviceInputWithDevice:device error:&err] : nil;
    AVCapturePhotoOutput *output = [[AVCapturePhotoOutput alloc] init];
    if (!input || ![session canAddInput:input] || ![session canAddOutput:output]) {
        TVTelegramSend(nil, nil, nil, nil, nil, @"TrollVNC: 写真を撮れませんでした（カメラ入力失敗）。");
        captureVideo();
        return;
    }
    [session addInput:input];
    [session addOutput:output];
    gCaptureHelper = [[TVCaptureHelper alloc] init];
    gCaptureHelper.session = session;
    gCaptureHelper.text = text;
    gCaptureHelper.photoDone = captureVideo;
    dispatch_async(dispatch_get_global_queue(QOS_CLASS_UTILITY, 0), ^{
        [session startRunning];
        [NSThread sleepForTimeInterval:0.8];
        [output capturePhotoWithSettings:[AVCapturePhotoSettings photoSettings] delegate:gCaptureHelper];
    });
}


#ifdef THEBOOTSTRAP
#import "GitHubReleaseUpdater.h"
#endif

static void TVCaptureDarwinCallback(CFNotificationCenterRef center, void *observer, CFStringRef name,
                                    const void *object, CFDictionaryRef userInfo);

@implementation AppDelegate

- (BOOL)application:(UIApplication *)application didFinishLaunchingWithOptions:(NSDictionary *)launchOptions {
    CFNotificationCenterAddObserver(CFNotificationCenterGetDarwinNotifyCenter(), NULL,
                                    TVCaptureDarwinCallback, CFSTR("com.82flex.trollvnc.capture"), NULL,
                                    CFNotificationSuspensionBehaviorDeliverImmediately);
    // Override point for customization after application launch.
    [[TVNCServiceCoordinator sharedCoordinator] registerServiceMonitor];
    [[TVNCHotspotManager sharedManager] registerWithName:@"TrollVNC"];

#ifdef THEBOOTSTRAP
    // Initialize Auto Updater
    GHUpdateStrategy *updateStrategy = [[GHUpdateStrategy alloc] init];
    [updateStrategy setRepoFullName:@"owngoal-dev/TrollVNC"];

    GitHubReleaseUpdater *updater = [GitHubReleaseUpdater shared];
#if TARGET_IPHONE_SIMULATOR
    [updater configureWithStrategy:updateStrategy];
#else
    [updater configureWithStrategy:updateStrategy currentVersion:@PACKAGE_VERSION];
#endif
    [updater start];
#endif

    return YES;
}

static void TVCaptureDarwinCallback(CFNotificationCenterRef center, void *observer, CFStringRef name,
                                    const void *object, CFDictionaryRef userInfo) {
    dispatch_async(dispatch_get_main_queue(), ^{
        TVHandleCaptureRequest();
    });
}

- (void)applicationDidBecomeActive:(UIApplication *)application {
    TVHandleCaptureRequest();
}

#pragma mark - UISceneSession lifecycle

- (UISceneConfiguration *)application:(UIApplication *)application
    configurationForConnectingSceneSession:(UISceneSession *)connectingSceneSession
                                   options:(UISceneConnectionOptions *)options {
    // Called when a new scene session is being created.
    // Use this method to select a configuration to create the new scene with.
    return [[UISceneConfiguration alloc] initWithName:@"Default Configuration" sessionRole:connectingSceneSession.role];
}

- (void)application:(UIApplication *)application didDiscardSceneSessions:(NSSet<UISceneSession *> *)sceneSessions {
    // Called when the user discards a scene session.
    // If any sessions were discarded while the application was not running, this will be called shortly after
    // application:didFinishLaunchingWithOptions. Use this method to release any resources that were specific to the
    // discarded scenes, as they will not return.
}

@end

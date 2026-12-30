import FlowDual
import BR29Tables
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

open FlowDual
open BR29Tables

namespace BR29Check2

theorem ok_2_2 : checkBucket capFn lbFn 2 2 lbTbl_2_2 [] = true := by decide +kernel
theorem cover_2_2 : BucketCovered capFn lbFn 2 2 lbTbl_2_2 := checkBucket_sound ok_2_2

private def claims_2_3 : List Claim := [
  ⟨2,3,2,3,1,.bySteps false 0 [.hullRow false 0 0 1]⟩,
  ⟨4,6,2,3,9,.bySteps false 0 [.hullRow false 0 0 1, .hullRow false 0 0 1, .hullRow false 0 0 1, .hullRow false 0 0 1, .hullRow false 0 (-1) 4, .hullRow false 0 (-1) 4, .hullRow false 0 (-1) 3, .hullRow false 0 (-1) 3, .hullRow false 1 (-3) 12]⟩,
  ⟨4,7,2,3,12,.bySteps true 11 [.hullRow false 0 (-1) 3]⟩,
  ⟨4,8,2,3,10000,.bySteps true 14 [.hullRow false 0 (-1) 4]⟩,
  ⟨4,9,2,3,10000,.avgCol⟩,
  ⟨6,6,2,3,15,.bySteps true 14 [.hullRow false 1 (-4) 18]⟩,
  ⟨6,7,2,3,18,.avgCol⟩,
  ⟨6,8,2,3,10000,.bySteps true 21 []⟩
]
theorem ok_2_3 : checkBucket capFn lbFn 2 3 lbTbl_2_3 claims_2_3 = true := by decide +kernel
theorem cover_2_3 : BucketCovered capFn lbFn 2 3 lbTbl_2_3 := checkBucket_sound ok_2_3

private def claims_2_4 : List Claim := [
  ⟨4,7,2,4,9,.bySteps false 0 [.hullRow false 0 0 1, .hullRow false 0 0 1, .hullRow false 0 0 1, .hullRow false 0 0 1, .hullRow false 0 (-1) 4, .hullRow false 0 (-1) 4, .hullRow false 0 (-1) 3, .hullRow false 0 (-1) 3, .hullRow false 1 (-3) 12]⟩,
  ⟨4,9,2,4,14,.bySteps false 0 [.hullRow false 0 0 1, .hullRow false 0 0 1, .hullRow false 0 0 1, .hullRow false 0 0 1, .hullRow false 0 0 1, .hullRow false 0 0 1, .hullRow false 0 (-1) 6, .hullRow false 0 (-1) 6, .hullRow false 0 (-1) 5, .hullRow false 0 (-1) 5, .hullRow false 0 (-1) 4, .hullRow false 0 (-1) 4, .hullRow false 1 (-3) 18, .hullRow false 1 (-3) 18]⟩,
  ⟨4,10,2,4,16,.avgCol⟩,
  ⟨4,11,2,4,10000,.bySteps true 18 []⟩,
  ⟨5,6,2,4,9,.bySteps false 0 [.hullRow false 0 0 1, .hullRow false 0 0 1, .hullRow false 0 0 1, .hullRow false 0 (-1) 3, .hullRow false 0 (-1) 3, .hullRow false 0 (-1) 3, .hullRow false 0 (-1) 2, .hullRow false 0 (-1) 2, .hullRow false 0 (-1) 2]⟩,
  ⟨4,12,2,4,10000,.avgCol⟩,
  ⟨5,7,2,4,12,.avgRow⟩,
  ⟨6,7,2,4,15,.avgRow⟩,
  ⟨5,8,2,4,14,.avgCol⟩,
  ⟨6,8,2,4,18,.avgCol⟩,
  ⟨6,9,2,4,10000,.bySteps true 21 [.hullRow false 0 (-1) 4]⟩
]
theorem ok_2_4 : checkBucket capFn lbFn 2 4 lbTbl_2_4 claims_2_4 = true := by decide +kernel
theorem cover_2_4 : BucketCovered capFn lbFn 2 4 lbTbl_2_4 := checkBucket_sound ok_2_4

private def claims_2_5 : List Claim := [
  ⟨5,8,2,5,11,.bySteps false 0 [.hullRow false 0 0 1, .hullRow false 0 0 1, .hullRow false 0 0 1, .hullRow false 0 0 1, .hullRow false 0 (-1) 4, .hullRow false 0 (-1) 4, .hullRow false 0 (-1) 4, .hullRow false 0 (-1) 3, .hullRow false 0 (-1) 3, .hullRow false 0 (-1) 3, .hullRow false 1 (-4) 16]⟩,
  ⟨6,8,2,5,14,.avgRow⟩,
  ⟨5,9,2,5,14,.bySteps true 13 [.hullRow false 0 (-1) 3]⟩,
  ⟨5,10,2,5,17,.bySteps true 16 [.hullRow false 1 (-4) 24]⟩,
  ⟨5,11,2,5,20,.bySteps true 19 [.hullRow false 0 (-1) 4]⟩,
  ⟨5,12,2,5,10000,.bySteps true 22 [.hullRow false 0 (-1) 5]⟩,
  ⟨5,13,2,5,10000,.avgCol⟩,
  ⟨7,8,2,5,17,.avgRow⟩,
  ⟨8,8,2,5,20,.avgRow⟩,
  ⟨7,10,2,5,10000,.bySteps false 0 [.hullRow false 0 0 1, .hullRow false 0 0 1, .hullRow false 0 0 1, .hullRow false 0 0 1, .hullRow false 0 0 1, .hullRow false 0 0 1, .hullRow false 0 (-1) 6, .hullRow false 0 (-1) 6, .hullRow false 0 (-1) 6, .hullRow false 0 (-1) 6, .hullRow false 0 (-1) 6, .hullRow false 0 (-1) 5, .hullRow false 0 (-1) 5, .hullRow false 0 (-1) 5, .hullRow false 0 (-1) 5, .hullRow false 0 (-1) 5, .hullRow false 0 (-1) 4, .hullRow false 0 (-1) 4, .hullRow false 0 (-1) 4, .hullRow false 0 (-1) 4, .hullRow false 0 (-1) 4, .hullRow false 1 (-6) 36, .hullRow false 1 (-6) 36, .hullRow false 1 (-5) 33, .hullRow false 1 (-4) 30, .hullRow false 1 (-3) 27]⟩,
  ⟨7,11,2,5,10000,.avgCol⟩,
  ⟨7,12,2,5,10000,.avgCol⟩,
  ⟨7,13,2,5,10000,.avgCol⟩,
  ⟨8,10,2,5,10000,.avgRow⟩,
  ⟨8,11,2,5,10000,.avgRow⟩,
  ⟨8,12,2,5,10000,.avgRow⟩
]
theorem ok_2_5 : checkBucket capFn lbFn 2 5 lbTbl_2_5 claims_2_5 = true := by decide +kernel
theorem cover_2_5 : BucketCovered capFn lbFn 2 5 lbTbl_2_5 := checkBucket_sound ok_2_5

private def claims_2_6 : List Claim := [
  ⟨6,8,2,6,11,.bySteps false 0 [.hullRow false 0 0 1, .hullRow false 0 0 1, .hullRow false 0 0 1, .hullRow false 0 (-1) 3, .hullRow false 0 (-1) 3, .hullRow false 0 (-1) 3, .hullRow false 0 (-1) 3, .hullRow false 0 (-1) 2, .hullRow false 0 (-1) 2, .hullRow false 0 (-1) 2, .hullRow false 0 (-1) 2]⟩,
  ⟨5,9,2,6,11,.bySteps false 0 [.hullRow false 0 0 1, .hullRow false 0 0 1, .hullRow false 0 0 1, .hullRow false 0 0 1, .hullRow false 0 (-1) 4, .hullRow false 0 (-1) 4, .hullRow false 0 (-1) 4, .hullRow false 0 (-1) 3, .hullRow false 0 (-1) 3, .hullRow false 0 (-1) 3, .hullRow false 1 (-4) 16]⟩,
  ⟨6,9,2,6,14,.avgRow⟩,
  ⟨5,10,2,6,14,.bySteps true 13 [.hullRow false 0 (-1) 3]⟩,
  ⟨5,11,2,6,17,.bySteps true 16 [.hullRow false 1 (-4) 24]⟩,
  ⟨6,11,2,6,21,.avgRow⟩,
  ⟨5,12,2,6,20,.bySteps true 19 [.hullRow false 0 (-1) 4]⟩,
  ⟨5,13,2,6,10000,.bySteps true 22 [.hullRow false 0 (-1) 5, .hullRow false 0 (-1) 5]⟩,
  ⟨5,14,2,6,10000,.avgCol⟩,
  ⟨5,15,2,6,10000,.avgCol⟩,
  ⟨5,16,2,6,10000,.avgCol⟩,
  ⟨7,9,2,6,17,.avgRow⟩,
  ⟨8,9,2,6,20,.avgRow⟩,
  ⟨9,9,2,6,23,.avgRow⟩,
  ⟨7,10,2,6,20,.bySteps true 19 [.hullRow false 0 (-1) 3]⟩,
  ⟨7,11,2,6,25,.avgRow⟩,
  ⟨7,12,2,6,28,.avgCol⟩,
  ⟨7,13,2,6,10000,.bySteps true 31 []⟩,
  ⟨7,14,2,6,10000,.avgCol⟩,
  ⟨8,11,2,6,29,.avgRow⟩,
  ⟨10,11,2,6,10000,.bySteps false 0 [.hullRow false 0 0 1, .hullRow false 0 0 1, .hullRow false 0 0 1, .hullRow false 0 0 1, .hullRow false 0 0 1, .hullRow false 0 0 1, .hullRow false 0 (-1) 6, .hullRow false 0 (-1) 6, .hullRow false 0 (-1) 6, .hullRow false 0 (-1) 6, .hullRow false 0 (-1) 6, .hullRow false 0 (-1) 6, .hullRow false 0 (-1) 6, .hullRow false 0 (-1) 6, .hullRow false 0 (-1) 5, .hullRow false 0 (-1) 5, .hullRow false 0 (-1) 5, .hullRow false 0 (-1) 5, .hullRow false 0 (-1) 5, .hullRow false 0 (-1) 5, .hullRow false 0 (-1) 5, .hullRow false 0 (-1) 5, .hullRow false 0 (-1) 4, .hullRow false 0 (-1) 4, .hullRow false 0 (-1) 4, .hullRow false 0 (-1) 4, .hullRow false 0 (-1) 4, .hullRow false 0 (-1) 4, .hullRow false 0 (-1) 4, .hullRow false 0 (-1) 4, .hullRow false 1 (-9) 54, .hullRow false 1 (-9) 54, .hullRow false 1 (-8) 51, .hullRow false 1 (-7) 48, .hullRow false 1 (-6) 45, .hullRow false 1 (-5) 42, .hullRow false 1 (-4) 39]⟩,
  ⟨11,11,2,6,10000,.avgRow⟩,
  ⟨10,12,2,6,10000,.avgCol⟩,
  ⟨10,13,2,6,10000,.avgCol⟩,
  ⟨10,14,2,6,10000,.avgCol⟩
]
theorem ok_2_6 : checkBucket capFn lbFn 2 6 lbTbl_2_6 claims_2_6 = true := by decide +kernel
theorem cover_2_6 : BucketCovered capFn lbFn 2 6 lbTbl_2_6 := checkBucket_sound ok_2_6

private def claims_2_7 : List Claim := [
  ⟨2,7,2,7,1,.bySteps false 0 [.hullRow false 0 0 1]⟩,
  ⟨7,9,2,7,13,.bySteps false 0 [.hullRow false 0 0 1, .hullRow false 0 0 1, .hullRow false 0 0 1, .hullRow false 0 (-1) 3, .hullRow false 0 (-1) 3, .hullRow false 0 (-1) 3, .hullRow false 0 (-1) 3, .hullRow false 0 (-1) 3, .hullRow false 0 (-1) 2, .hullRow false 0 (-1) 2, .hullRow false 0 (-1) 2, .hullRow false 0 (-1) 2, .hullRow false 0 (-1) 2]⟩,
  ⟨6,10,2,7,13,.bySteps false 0 [.hullRow false 0 0 1, .hullRow false 0 0 1, .hullRow false 0 0 1, .hullRow false 0 0 1, .hullRow false 0 (-1) 4, .hullRow false 0 (-1) 4, .hullRow false 0 (-1) 4, .hullRow false 0 (-1) 4, .hullRow false 0 (-1) 3, .hullRow false 0 (-1) 3, .hullRow false 0 (-1) 3, .hullRow false 0 (-1) 3, .hullRow false 1 (-5) 20]⟩,
  ⟨7,10,2,7,16,.avgRow⟩,
  ⟨8,10,2,7,19,.avgRow⟩,
  ⟨9,10,2,7,22,.avgRow⟩,
  ⟨10,10,2,7,25,.avgRow⟩,
  ⟨6,11,2,7,17,.bySteps true 15 [.hullRow false 0 (-1) 3, .hullRow false 0 (-1) 3]⟩,
  ⟨7,11,2,7,20,.avgRow⟩,
  ⟨8,11,2,7,23,.avgRow⟩,
  ⟨9,11,2,7,26,.avgRow⟩,
  ⟨5,12,2,7,16,.bySteps false 0 [.hullRow false 0 0 1, .hullRow false 0 0 1, .hullRow false 0 0 1, .hullRow false 0 0 1, .hullRow false 0 0 1, .hullRow false 0 0 1, .hullRow false 0 (-1) 6, .hullRow false 0 (-1) 6, .hullRow false 0 (-1) 6, .hullRow false 0 (-1) 5, .hullRow false 0 (-1) 5, .hullRow false 0 (-1) 5, .hullRow false 0 (-1) 4, .hullRow false 0 (-1) 4, .hullRow false 0 (-1) 4, .hullRow false 1 (-4) 24]⟩,
  ⟨6,12,2,7,20,.avgRow⟩,
  ⟨7,12,2,7,24,.avgRow⟩,
  ⟨8,12,2,7,28,.avgRow⟩,
  ⟨9,12,2,7,32,.avgRow⟩,
  ⟨5,13,2,7,19,.bySteps true 18 [.hullRow false 0 (-1) 4]⟩,
  ⟨6,13,2,7,23,.avgRow⟩,
  ⟨7,13,2,7,28,.bySteps false 27 [.hullRow false 0 (-1) 4]⟩,
  ⟨8,13,2,7,32,.avgRow⟩,
  ⟨9,13,2,7,36,.avgRow⟩,
  ⟨5,14,2,7,23,.bySteps true 21 [.hullRow false 1 (-4) 32, .hullRow false 1 (-3) 28]⟩,
  ⟨7,14,2,7,10000,.bySteps true 31 [.hullRow false 0 (-1) 5]⟩,
  ⟨8,14,2,7,10000,.avgRow⟩,
  ⟨9,14,2,7,10000,.avgRow⟩,
  ⟨14,14,2,7,10000,.avgCol⟩,
  ⟨5,15,2,7,25,.avgCol⟩,
  ⟨7,15,2,7,10000,.avgCol⟩,
  ⟨8,15,2,7,10000,.avgRow⟩,
  ⟨9,15,2,7,10000,.avgRow⟩,
  ⟨14,15,2,7,10000,.avgCol⟩,
  ⟨5,16,2,7,10000,.bySteps true 27 []⟩,
  ⟨7,16,2,7,10000,.avgCol⟩,
  ⟨8,16,2,7,10000,.avgRow⟩,
  ⟨5,17,2,7,10000,.avgCol⟩,
  ⟨5,18,2,7,10000,.avgCol⟩
]
theorem ok_2_7 : checkBucket capFn lbFn 2 7 lbTbl_2_7 claims_2_7 = true := by decide +kernel
theorem cover_2_7 : BucketCovered capFn lbFn 2 7 lbTbl_2_7 := checkBucket_sound ok_2_7

private def claims_2_8 : List Claim := [
  ⟨2,8,2,8,1,.bySteps false 0 [.hullRow false 0 0 1]⟩,
  ⟨8,10,2,8,15,.bySteps false 0 [.hullRow false 0 0 1, .hullRow false 0 0 1, .hullRow false 0 0 1, .hullRow false 0 (-1) 3, .hullRow false 0 (-1) 3, .hullRow false 0 (-1) 3, .hullRow false 0 (-1) 3, .hullRow false 0 (-1) 3, .hullRow false 0 (-1) 3, .hullRow false 0 (-1) 2, .hullRow false 0 (-1) 2, .hullRow false 0 (-1) 2, .hullRow false 0 (-1) 2, .hullRow false 0 (-1) 2, .hullRow false 0 (-1) 2]⟩,
  ⟨9,10,2,8,17,.avgRow⟩,
  ⟨6,11,2,8,13,.bySteps false 0 [.hullRow false 0 0 1, .hullRow false 0 0 1, .hullRow false 0 0 1, .hullRow false 0 0 1, .hullRow false 0 (-1) 4, .hullRow false 0 (-1) 4, .hullRow false 0 (-1) 4, .hullRow false 0 (-1) 4, .hullRow false 0 (-1) 3, .hullRow false 0 (-1) 3, .hullRow false 0 (-1) 3, .hullRow false 0 (-1) 3, .hullRow false 1 (-5) 20]⟩,
  ⟨7,11,2,8,16,.avgRow⟩,
  ⟨8,11,2,8,19,.avgRow⟩,
  ⟨9,11,2,8,22,.avgRow⟩,
  ⟨10,11,2,8,25,.avgRow⟩,
  ⟨11,11,2,8,28,.avgRow⟩,
  ⟨6,12,2,8,17,.bySteps true 15 [.hullRow false 0 (-1) 3, .hullRow false 0 (-1) 3]⟩,
  ⟨8,12,2,8,23,.bySteps true 21 [.hullRow false 0 (-1) 3, .hullRow false 0 (-1) 3]⟩,
  ⟨9,12,2,8,26,.avgRow⟩,
  ⟨10,12,2,8,29,.avgRow⟩,
  ⟨5,13,2,8,16,.bySteps false 0 [.hullRow false 0 0 1, .hullRow false 0 0 1, .hullRow false 0 0 1, .hullRow false 0 0 1, .hullRow false 0 0 1, .hullRow false 0 0 1, .hullRow false 0 (-1) 6, .hullRow false 0 (-1) 6, .hullRow false 0 (-1) 6, .hullRow false 0 (-1) 5, .hullRow false 0 (-1) 5, .hullRow false 0 (-1) 5, .hullRow false 0 (-1) 4, .hullRow false 0 (-1) 4, .hullRow false 0 (-1) 4, .hullRow false 1 (-4) 24]⟩,
  ⟨6,13,2,8,20,.avgRow⟩,
  ⟨7,13,2,8,24,.avgRow⟩,
  ⟨8,13,2,8,28,.avgRow⟩,
  ⟨9,13,2,8,32,.avgRow⟩,
  ⟨10,13,2,8,36,.avgRow⟩,
  ⟨11,13,2,8,40,.avgRow⟩,
  ⟨12,13,2,8,44,.avgRow⟩,
  ⟨13,13,2,8,48,.avgRow⟩,
  ⟨5,14,2,8,19,.bySteps true 18 [.hullRow false 0 (-1) 4]⟩,
  ⟨6,14,2,8,23,.avgRow⟩,
  ⟨8,14,2,8,32,.bySteps true 31 [.hullRow false 0 (-1) 4]⟩,
  ⟨9,14,2,8,36,.avgRow⟩,
  ⟨12,14,2,8,48,.avgCol⟩,
  ⟨5,15,2,8,22,.bySteps true 21 [.hullRow false 1 (-4) 32]⟩,
  ⟨6,15,2,8,27,.avgRow⟩,
  ⟨7,15,2,8,10000,.bySteps false 32 [.hullRow false 1 (-3) 36, .hullRow false 1 (-2) 32]⟩,
  ⟨8,15,2,8,10000,.avgRow⟩,
  ⟨9,15,2,8,10000,.avgRow⟩,
  ⟨12,15,2,8,10000,.bySteps true 52 [.hullRow false 0 (-1) 5]⟩,
  ⟨15,15,2,8,10000,.avgCol⟩,
  ⟨5,16,2,8,25,.bySteps true 24 [.hullRow false 0 (-1) 5]⟩,
  ⟨6,16,2,8,30,.avgRow⟩,
  ⟨7,16,2,8,10000,.avgCol⟩,
  ⟨8,16,2,8,10000,.avgRow⟩,
  ⟨9,16,2,8,10000,.avgRow⟩,
  ⟨15,16,2,8,10000,.avgCol⟩,
  ⟨5,17,2,8,10000,.bySteps true 27 [.hullRow false 0 (-1) 6]⟩,
  ⟨7,17,2,8,10000,.avgCol⟩,
  ⟨8,17,2,8,10000,.avgRow⟩,
  ⟨5,18,2,8,10000,.avgCol⟩,
  ⟨7,18,2,8,10000,.avgCol⟩,
  ⟨8,18,2,8,10000,.avgRow⟩,
  ⟨5,19,2,8,10000,.avgCol⟩,
  ⟨7,19,2,8,10000,.avgCol⟩,
  ⟨5,20,2,8,10000,.avgCol⟩
]
theorem ok_2_8 : checkBucket capFn lbFn 2 8 lbTbl_2_8 claims_2_8 = true := by decide +kernel
theorem cover_2_8 : BucketCovered capFn lbFn 2 8 lbTbl_2_8 := checkBucket_sound ok_2_8

private def claims_2_9 : List Claim := [
  ⟨8,11,2,9,15,.bySteps false 0 [.hullRow false 0 0 1, .hullRow false 0 0 1, .hullRow false 0 0 1, .hullRow false 0 (-1) 3, .hullRow false 0 (-1) 3, .hullRow false 0 (-1) 3, .hullRow false 0 (-1) 3, .hullRow false 0 (-1) 3, .hullRow false 0 (-1) 3, .hullRow false 0 (-1) 2, .hullRow false 0 (-1) 2, .hullRow false 0 (-1) 2, .hullRow false 0 (-1) 2, .hullRow false 0 (-1) 2, .hullRow false 0 (-1) 2]⟩,
  ⟨7,12,2,9,15,.bySteps false 0 [.hullRow false 0 0 1, .hullRow false 0 0 1, .hullRow false 0 0 1, .hullRow false 0 0 1, .hullRow false 0 (-1) 4, .hullRow false 0 (-1) 4, .hullRow false 0 (-1) 4, .hullRow false 0 (-1) 4, .hullRow false 0 (-1) 4, .hullRow false 0 (-1) 3, .hullRow false 0 (-1) 3, .hullRow false 0 (-1) 3, .hullRow false 0 (-1) 3, .hullRow false 0 (-1) 3, .hullRow false 1 (-6) 24]⟩,
  ⟨8,12,2,9,18,.avgRow⟩,
  ⟨6,13,2,9,17,.bySteps false 0 [.hullRow false 0 0 1, .hullRow false 0 0 1, .hullRow false 0 0 1, .hullRow false 0 0 1, .hullRow false 0 0 1, .hullRow false 0 (-1) 5, .hullRow false 0 (-1) 5, .hullRow false 0 (-1) 5, .hullRow false 0 (-1) 5, .hullRow false 0 (-1) 4, .hullRow false 0 (-1) 4, .hullRow false 0 (-1) 4, .hullRow false 0 (-1) 4, .hullRow false 0 (-1) 3, .hullRow false 0 (-1) 3, .hullRow false 0 (-1) 3, .hullRow false 0 (-1) 3]⟩,
  ⟨8,13,2,9,23,.bySteps true 20 [.hullRow false 0 (-1) 3, .hullRow false 0 (-1) 3, .hullRow false 0 (-1) 3]⟩,
  ⟨5,14,2,9,16,.bySteps false 0 [.hullRow false 0 0 1, .hullRow false 0 0 1, .hullRow false 0 0 1, .hullRow false 0 0 1, .hullRow false 0 0 1, .hullRow false 0 0 1, .hullRow false 0 (-1) 6, .hullRow false 0 (-1) 6, .hullRow false 0 (-1) 6, .hullRow false 0 (-1) 5, .hullRow false 0 (-1) 5, .hullRow false 0 (-1) 5, .hullRow false 0 (-1) 4, .hullRow false 0 (-1) 4, .hullRow false 0 (-1) 4, .hullRow false 1 (-4) 24]⟩,
  ⟨6,14,2,9,20,.avgRow⟩,
  ⟨7,14,2,9,24,.avgRow⟩,
  ⟨8,14,2,9,28,.avgRow⟩,
  ⟨9,14,2,9,32,.avgRow⟩,
  ⟨10,14,2,9,36,.avgRow⟩,
  ⟨11,14,2,9,40,.avgRow⟩,
  ⟨12,14,2,9,44,.avgRow⟩,
  ⟨13,14,2,9,48,.avgRow⟩,
  ⟨14,14,2,9,52,.avgRow⟩,
  ⟨5,15,2,9,19,.bySteps true 18 [.hullRow false 0 (-1) 4]⟩,
  ⟨6,15,2,9,23,.avgRow⟩,
  ⟨9,15,2,9,35,.avgCol⟩,
  ⟨11,15,2,9,44,.bySteps true 43 [.hullRow false 0 (-1) 4]⟩,
  ⟨5,16,2,9,22,.bySteps true 21 [.hullRow false 1 (-4) 32]⟩,
  ⟨6,16,2,9,27,.avgRow⟩,
  ⟨8,16,2,9,10000,.bySteps false 0 [.hullRow false 0 0 1, .hullRow false 0 0 1, .hullRow false 0 0 1, .hullRow false 0 0 1, .hullRow false 0 0 1, .hullRow false 0 0 1, .hullRow false 0 0 1, .hullRow false 0 0 1, .hullRow false 0 (-1) 8, .hullRow false 0 (-1) 8, .hullRow false 0 (-1) 8, .hullRow false 0 (-1) 8, .hullRow false 0 (-1) 8, .hullRow false 0 (-1) 8, .hullRow false 0 (-1) 7, .hullRow false 0 (-1) 7, .hullRow false 0 (-1) 7, .hullRow false 0 (-1) 7, .hullRow false 0 (-1) 7, .hullRow false 0 (-1) 7, .hullRow false 0 (-1) 6, .hullRow false 0 (-1) 6, .hullRow false 0 (-1) 6, .hullRow false 0 (-1) 6, .hullRow false 0 (-1) 6, .hullRow false 0 (-1) 6, .hullRow false 0 (-1) 5, .hullRow false 0 (-1) 5, .hullRow false 0 (-1) 5, .hullRow false 0 (-1) 5, .hullRow false 0 (-1) 5, .hullRow false 0 (-1) 5, .hullRow false 1 (-7) 56, .hullRow false 1 (-7) 56, .hullRow false 1 (-6) 52, .hullRow false 1 (-5) 48, .hullRow false 1 (-4) 44, .hullRow false 1 (-3) 40, .hullRow false 1 (-2) 36]⟩,
  ⟨9,16,2,9,10000,.avgRow⟩,
  ⟨11,16,2,9,10000,.bySteps true 47 [.hullRow false 0 (-1) 5, .hullRow false 0 (-1) 5, .hullRow false 0 (-1) 5, .hullRow false 0 (-1) 5]⟩,
  ⟨16,16,2,9,10000,.avgCol⟩,
  ⟨5,17,2,9,25,.bySteps true 24 [.hullRow false 0 (-1) 5]⟩,
  ⟨6,17,2,9,30,.avgRow⟩,
  ⟨8,17,2,9,10000,.avgCol⟩,
  ⟨9,17,2,9,10000,.avgRow⟩,
  ⟨11,17,2,9,10000,.avgCol⟩,
  ⟨16,17,2,9,10000,.avgCol⟩,
  ⟨5,18,2,9,10000,.bySteps true 27 [.hullRow false 0 (-1) 6, .hullRow false 0 (-1) 6]⟩,
  ⟨8,18,2,9,10000,.avgCol⟩,
  ⟨9,18,2,9,10000,.avgRow⟩,
  ⟨11,18,2,9,10000,.avgCol⟩,
  ⟨5,19,2,9,10000,.avgCol⟩,
  ⟨8,19,2,9,10000,.avgCol⟩,
  ⟨11,19,2,9,10000,.avgCol⟩,
  ⟨5,20,2,9,10000,.avgCol⟩,
  ⟨8,20,2,9,10000,.avgCol⟩,
  ⟨5,21,2,9,10000,.avgCol⟩,
  ⟨5,22,2,9,10000,.avgCol⟩
]
theorem ok_2_9 : checkBucket capFn lbFn 2 9 lbTbl_2_9 claims_2_9 = true := by decide +kernel
theorem cover_2_9 : BucketCovered capFn lbFn 2 9 lbTbl_2_9 := checkBucket_sound ok_2_9

end BR29Check2

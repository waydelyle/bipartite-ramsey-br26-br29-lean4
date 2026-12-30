import FlowDual
import BR29Tables
import BR29Check2
import BR29Check3
import BR29Check4
import BR29Check5
import BR29Check6
import BR29Check7
import BR29Check8
import BR29Check9
set_option maxHeartbeats 2000000

open FlowDual
open BR29Tables

namespace BR29Cert

theorem lbs_valid : LbsValidFn lbFn := by
  apply lbsValidFn_of_cover caps_valid
  intro m n a b hm hn ha2 ha10 hb2 hb10 hne
  match a, ha2, ha10 with
  | 2, _, _ =>
    match b, hb2, hb10 with
    | 2, _, _ => exact BR29Check2.cover_2_2 m n hm hn hne
    | 3, _, _ => exact BR29Check2.cover_2_3 m n hm hn hne
    | 4, _, _ => exact BR29Check2.cover_2_4 m n hm hn hne
    | 5, _, _ => exact BR29Check2.cover_2_5 m n hm hn hne
    | 6, _, _ => exact BR29Check2.cover_2_6 m n hm hn hne
    | 7, _, _ => exact BR29Check2.cover_2_7 m n hm hn hne
    | 8, _, _ => exact BR29Check2.cover_2_8 m n hm hn hne
    | 9, _, _ => exact BR29Check2.cover_2_9 m n hm hn hne
    | 0, h, _ | 1, h, _ | _ + 10, _, h => omega
  | 3, _, _ =>
    match b, hb2, hb10 with
    | 2, _, _ => exact BR29Check3.cover_3_2 m n hm hn hne
    | 3, _, _ => exact BR29Check3.cover_3_3 m n hm hn hne
    | 4, _, _ => exact BR29Check3.cover_3_4 m n hm hn hne
    | 5, _, _ => exact BR29Check3.cover_3_5 m n hm hn hne
    | 6, _, _ => exact BR29Check3.cover_3_6 m n hm hn hne
    | 7, _, _ => exact BR29Check3.cover_3_7 m n hm hn hne
    | 8, _, _ => exact BR29Check3.cover_3_8 m n hm hn hne
    | 9, _, _ => exact BR29Check3.cover_3_9 m n hm hn hne
    | 0, h, _ | 1, h, _ | _ + 10, _, h => omega
  | 4, _, _ =>
    match b, hb2, hb10 with
    | 2, _, _ => exact BR29Check4.cover_4_2 m n hm hn hne
    | 3, _, _ => exact BR29Check4.cover_4_3 m n hm hn hne
    | 4, _, _ => exact BR29Check4.cover_4_4 m n hm hn hne
    | 5, _, _ => exact BR29Check4.cover_4_5 m n hm hn hne
    | 6, _, _ => exact BR29Check4.cover_4_6 m n hm hn hne
    | 7, _, _ => exact BR29Check4.cover_4_7 m n hm hn hne
    | 8, _, _ => exact BR29Check4.cover_4_8 m n hm hn hne
    | 9, _, _ => exact BR29Check4.cover_4_9 m n hm hn hne
    | 0, h, _ | 1, h, _ | _ + 10, _, h => omega
  | 5, _, _ =>
    match b, hb2, hb10 with
    | 2, _, _ => exact BR29Check5.cover_5_2 m n hm hn hne
    | 3, _, _ => exact BR29Check5.cover_5_3 m n hm hn hne
    | 4, _, _ => exact BR29Check5.cover_5_4 m n hm hn hne
    | 5, _, _ => exact BR29Check5.cover_5_5 m n hm hn hne
    | 6, _, _ => exact BR29Check5.cover_5_6 m n hm hn hne
    | 7, _, _ => exact BR29Check5.cover_5_7 m n hm hn hne
    | 8, _, _ => exact BR29Check5.cover_5_8 m n hm hn hne
    | 9, _, _ => exact BR29Check5.cover_5_9 m n hm hn hne
    | 0, h, _ | 1, h, _ | _ + 10, _, h => omega
  | 6, _, _ =>
    match b, hb2, hb10 with
    | 2, _, _ => exact BR29Check6.cover_6_2 m n hm hn hne
    | 3, _, _ => exact BR29Check6.cover_6_3 m n hm hn hne
    | 4, _, _ => exact BR29Check6.cover_6_4 m n hm hn hne
    | 5, _, _ => exact BR29Check6.cover_6_5 m n hm hn hne
    | 6, _, _ => exact BR29Check6.cover_6_6 m n hm hn hne
    | 7, _, _ => exact BR29Check6.cover_6_7 m n hm hn hne
    | 8, _, _ => exact BR29Check6.cover_6_8 m n hm hn hne
    | 9, _, _ => exact BR29Check6.cover_6_9 m n hm hn hne
    | 0, h, _ | 1, h, _ | _ + 10, _, h => omega
  | 7, _, _ =>
    match b, hb2, hb10 with
    | 2, _, _ => exact BR29Check7.cover_7_2 m n hm hn hne
    | 3, _, _ => exact BR29Check7.cover_7_3 m n hm hn hne
    | 4, _, _ => exact BR29Check7.cover_7_4 m n hm hn hne
    | 5, _, _ => exact BR29Check7.cover_7_5 m n hm hn hne
    | 6, _, _ => exact BR29Check7.cover_7_6 m n hm hn hne
    | 7, _, _ => exact BR29Check7.cover_7_7 m n hm hn hne
    | 8, _, _ => exact BR29Check7.cover_7_8 m n hm hn hne
    | 9, _, _ => exact BR29Check7.cover_7_9 m n hm hn hne
    | 0, h, _ | 1, h, _ | _ + 10, _, h => omega
  | 8, _, _ =>
    match b, hb2, hb10 with
    | 2, _, _ => exact BR29Check8.cover_8_2 m n hm hn hne
    | 3, _, _ => exact BR29Check8.cover_8_3 m n hm hn hne
    | 4, _, _ => exact BR29Check8.cover_8_4 m n hm hn hne
    | 5, _, _ => exact BR29Check8.cover_8_5 m n hm hn hne
    | 6, _, _ => exact BR29Check8.cover_8_6 m n hm hn hne
    | 7, _, _ => exact BR29Check8.cover_8_7 m n hm hn hne
    | 8, _, _ => exact BR29Check8.cover_8_8 m n hm hn hne
    | 9, _, _ => exact BR29Check8.cover_8_9 m n hm hn hne
    | 0, h, _ | 1, h, _ | _ + 10, _, h => omega
  | 9, _, _ =>
    match b, hb2, hb10 with
    | 2, _, _ => exact BR29Check9.cover_9_2 m n hm hn hne
    | 3, _, _ => exact BR29Check9.cover_9_3 m n hm hn hne
    | 4, _, _ => exact BR29Check9.cover_9_4 m n hm hn hne
    | 5, _, _ => exact BR29Check9.cover_9_5 m n hm hn hne
    | 6, _, _ => exact BR29Check9.cover_9_6 m n hm hn hne
    | 7, _, _ => exact BR29Check9.cover_9_7 m n hm hn hne
    | 8, _, _ => exact BR29Check9.cover_9_8 m n hm hn hne
    | 9, _, _ => exact BR29Check9.cover_9_9 m n hm hn hne
    | 0, h, _ | 1, h, _ | _ + 10, _, h => omega
  | 0, h, _ | 1, h, _ | _ + 10, _, h => omega

theorem cap_37_37_val : getCapFn capFn 37 37 = 239 := by decide +kernel
theorem lb_36_32_val : getLbFn lbFn 36 32 8 9 = 10000 := by decide +kernel
theorem lb_36_31_val : getLbFn lbFn 36 31 8 9 = 198 := by decide +kernel

theorem cap_37_37_le_239 : Cap 37 37 239 := by
  rw [← cap_37_37_val]
  exact caps_valid 37 37

theorem bound_36_32_8_9_unsat : Bound 36 32 8 9 10000 := by
  rw [← lb_36_32_val]
  exact lbs_valid 36 32 8 9

theorem bound_36_31_8_9_ge_198 : Bound 36 31 8 9 198 := by
  rw [← lb_36_31_val]
  exact lbs_valid 36 31 8 9

end BR29Cert

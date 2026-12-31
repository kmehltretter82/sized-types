-- Compatibility import for the 4.33.1 source path.
module
public import Mathlib.Basic.Logic.Basic

-- Restore the 4.33 signatures only in the mission namespace.
public section
namespace LaarakkerOttenVanDenBerg2026.V2

universe u v

theorem ULift.ext {α : Type u} (x y : ULift.{v} α) (h : x.down = y.down) : x = y :=
  _root_.ULift.ext h

theorem dif_pos {c : Prop} {inst : Decidable c} (hc : c)
    {α : Sort u} {t : c → α} {e : ¬c → α} : @dite α c inst t e = t hc :=
  dite_eq_left hc

theorem dif_neg {c : Prop} {inst : Decidable c} (hnc : ¬c)
    {α : Sort u} {t : c → α} {e : ¬c → α} : @dite α c inst t e = e hnc :=
  dite_eq_right hnc

end LaarakkerOttenVanDenBerg2026.V2

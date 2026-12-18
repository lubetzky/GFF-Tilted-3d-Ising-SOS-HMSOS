-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusBareReanchor
import all TiltedIsing.Impl.RG.ReferenceUVTorusCellLift
import Mathlib.Tactic

/-! # Exact length conversion of the projected receiving test -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

private theorem circleCellLift_mul_period (s L : ℝ) (hs : 0 < s)
    [hL : Fact (0 < L)] [Fact (0 < s*L)] (x : ℝ) :
    referenceUV_circleCellLift (s*L) ((s*x : ℝ) : AddCircle (s*L)) =
      s * referenceUV_circleCellLift L (x : AddCircle L) := by
  let y := referenceUV_circleCellLift L (x : AddCircle L)
  let e := AddCircle.equivAddCircle L (s*L) hL.out.ne' (mul_pos hs hL.out).ne'
  have he (v : ℝ) : e (v : AddCircle L) = ((s*v : ℝ) : AddCircle (s*L)) := by
    rw [show e (v : AddCircle L) = ((v * (L⁻¹ * (s*L)) : ℝ) : AddCircle (s*L)) from
      AddCircle.equivAddCircle_apply_mk L (s*L) hL.out.ne' (mul_pos hs hL.out).ne' v]
    congr 1
    field_simp [hL.out.ne']
  have hq : ((s*y : ℝ) : AddCircle (s*L)) = (s*x : ℝ) := by
    rw [← he y, ← he x]
    exact congrArg e (circleCellLift_quotient L (x : AddCircle L))
  have hy : y ∈ Set.Ioc (-L/2) (-L/2+L) :=
    (AddCircle.measurableEquivIoc L (-L/2) (x : AddCircle L)).property
  have hmem : s*y ∈ Set.Ioc (-(s*L)/2) (-(s*L)/2+s*L) := by
    refine ⟨?_,?_⟩
    · nlinarith [mul_lt_mul_of_pos_left hy.1 hs]
    · nlinarith [mul_le_mul_of_nonneg_left hy.2 hs.le]
  rw [← hq]
  exact congrArg Subtype.val (AddCircle.equivIoc_coe_eq (p := s*L) hmem)

private theorem squareCellLift_smul_period (s L : ℝ) (hs : 0 < s)
    [Fact (0 < L)] [Fact (0 < s*L)] (x : ℝ × ℝ) :
    referenceUV_squareCellLift (s*L) (referenceUV_toSquareTorus (s*L) (s • x)) =
      s • referenceUV_squareCellLift L (referenceUV_toSquareTorus L x) :=
  Prod.ext (circleCellLift_mul_period s L hs x.1) (circleCellLift_mul_period s L hs x.2)

/-- Undoing the C.3 length dilation commutes with pinning each retained
position to the chosen output slot. The same identity holds on the
boundary of the fundamental square, so the period image of every
retained slot is preserved (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem nativeCenteredProjectedWrap_dilate
    {I : Type*} (s L : ℝ) (hs : 0 < s) [hL : Fact (0 < L)] [Fact (0 < s*L)]
    (anchor : I) (x : I → ℝ × ℝ) :
    (∀ i, referenceUV_wrapReanchor (s*L) anchor (fun k => s • x k) i =
      s • referenceUV_wrapReanchor L anchor x i) ∧
    referenceUV_wrapImages (s*L) anchor (fun k => s • x k) =
      referenceUV_wrapImages L anchor x := by
  have hwrap (i : I) : referenceUV_wrapReanchor (s*L) anchor (fun k => s • x k) i =
      s • referenceUV_wrapReanchor L anchor x i := by
    change referenceUV_squareCellLift (s*L)
      (referenceUV_toSquareTorus (s*L) (s • x i - s • x anchor)) =
        s • referenceUV_squareCellLift L (referenceUV_toSquareTorus L (x i-x anchor))
    rw [← smul_sub, squareCellLift_smul_period s L hs]
  refine ⟨hwrap,?_⟩
  funext i
  unfold referenceUV_wrapImages
  rw [hwrap, ← smul_sub]
  simp only [referenceUV_liftImageIndex, Prod.smul_fst, Prod.smul_snd, ← mul_sub, smul_eq_mul]
  have hratio (v : ℝ) : s*v/(s*L) = v/L := by field_simp [hs.ne', hL.out.ne']
  simp only [hratio]

end TiltedIsing.Impl.Reference.Packet7R1

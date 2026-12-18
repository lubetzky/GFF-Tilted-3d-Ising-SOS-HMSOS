-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowLift
public import TiltedIsing.Impl.Reference.C3AnnularFourierUnits
import all TiltedIsing.Impl.Reference.C3AnnularCanonicalVertex
import TiltedIsing.Impl.Reference.C3AnnularTopMask
public import TiltedIsing.Impl.Reference.PositionHistoryTorusLimit
import TiltedIsing.Impl.Reference.GMT17PureLocalImageIdentity
import Mathlib.Tactic

/-! # Finite-window line in the transported C.3 units -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.GMT20Parameters

/-- On the cofinal upper band, the window line is the dilated canonical spatial line
with its explicit scalar. The canonical occurrence matrix inserts its minus sign separately. -/
theorem nativeLine_eq_dilatedTopBand (w : Window) (b : Bool) (x : ℝ × ℝ)
    (k : ℤ) (top : NativeUVC3TopDilation) (M : ℕ) (hM : 1 ≤ M)
    (hN : (w.M : ℤ) = (M : ℤ) + k + 1)
    (hk : (2 : ℝ)^k ≤ packet7InitialRadius w.D / 2)
    (htop : ∀ n, (packet7C3Parameters w.D).uvCutoff w.L (w.M : ℤ) n =
      nativeUVC3TopCutoff ((packet7InitialRadius w.D / 2)*w.L) top M n) :
    let s := packet7InitialRadius w.D / 2
    let T := s*w.L
    let hs := Packet7R1.packet7InitialRadius_half_pos w.D
    nativeLine w b x =
      ((s : ℂ) / ((packet7C3Parameters w.D).sqrtDisc : ℂ)) *
        nativeUVC3TopSpatialBand T (mul_pos hs w.pos) top 0 M b (s • x) := by
  classical
  intro s T hs
  let P := packet7C3Parameters w.D
  let hT := mul_pos hs w.pos
  let N := (M : ℤ)+k+1
  have hN' : (w.M : ℤ) = N := hN
  let d := gmt20NativeUVRadius N
  let R := ReferenceDensityTorusFieldMode T hT (M+1)
  let e := packet7C3_uvMode_topEmbedding s w.L hs w.pos k hk M
  let F (a : R) :=
    if a.1 = b then nativeUVC3TopBandMultiplier T top 0 M b a.2.val *
      Complex.exp (referenceDensityTorusRawFourierPhase T a.2.val (s • x)) else 0
  have hCut (m : ℤ × ℤ) (hm : m ∉ irModes d w.L) : nativeUVC3TopCutoff T top M m = 0 := by
    rw [← htop, ← packet7C3_uvCutoff_eq, hN]
    apply packet7C3UVProfile.eq_zero
    have hrad : d ≤ planeNorm (adaptedMode w.L m) :=
      le_planeNorm_of_not_mem_irModes (by dsimp only [d, gmt20NativeUVRadius]; positivity) w.pos hm
    rw [chartInv_modeMomentum, zpow_neg, ← div_eq_inv_mul]
    apply (le_div_iff₀ (by positivity : 0 < (2 : ℝ)^N)).mpr
    simpa only [d, gmt20NativeUVRadius, zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0), mul_comm]
      using hrad
  have hZero (a : R) (ha : ¬ ∃ p, e p = a) : F a = 0 := by
    have hout : a.2.val ∉ irModes d w.L := by
      intro hm
      let u : ℤˣ := if a.1 then 1 else -1
      refine ha ⟨(⟨a.2.val,hm⟩,u), Prod.ext ?_ (Subtype.ext rfl)⟩
      change decide (u = 1) = a.1
      cases h : a.1 <;> simp [u, h]
    have ht := hCut a.2.val hout
    have hz := packet7C3_scaleZeroCutoff_zero_of_topCutoff_zero T top M hM a.2.val ht
    simp [F, nativeUVC3TopBandMultiplier, ht, hz]
  have hphase (m : ℤ × ℤ) :
      -Complex.I * (dot (adaptedMode w.L m) x : ℂ) =
        referenceDensityTorusRawFourierPhase T m (s • x) := by
    rw [nativeUVC3_adaptedMode_dilate s w.L hs w.pos]
    change -Complex.I * (dot (s • adaptedMode T m) x : ℂ) =
      -Complex.I * (dot (adaptedMode T m) (s • x) : ℂ)
    congr 2
    simp only [dot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  let C : ℂ := ((s : ℂ)^3 * (P.sqrtDisc : ℂ))⁻¹ * (T : ℂ)^2
  have hterm (i : Fin (irDim d w.L)) :
      (let a := (irEquiv d w.L).symm i
       if decide (a.2 = 1) = b ∧ packet7C3UVProfile.cutoff P w.L N a.1.val ≠ 0 then
         gmt20NativeUVCovariance P packet7C3UVProfile (packet7InitialRadius w.D) w.L N i *
           Complex.exp (-Complex.I * (dot (adaptedMode w.L a.1.val) x : ℂ))
       else 0) = C * F (e ((irEquiv d w.L).symm i)) := by
    let a := (irEquiv d w.L).symm i
    have hcov := packet7C3_uvCovariance_eq_topBand w.D w.L w.pos N top M
      (by rw [← hN']; exact htop) i
    change gmt20NativeUVCovariance P packet7C3UVProfile (packet7InitialRadius w.D) w.L N i =
      ((s : ℂ)^3 * (P.sqrtDisc : ℂ))⁻¹ *
        ((T : ℂ)^2 * nativeUVC3TopBandMultiplier T top 0 M (decide (a.2 = 1)) a.1.val) at hcov
    change (if decide (a.2 = 1) = b ∧ packet7C3UVProfile.cutoff P w.L N a.1.val ≠ 0 then
      _ else 0) = C * (if decide (a.2 = 1) = b then nativeUVC3TopBandMultiplier T top 0 M
        b a.1.val * Complex.exp (referenceDensityTorusRawFourierPhase T a.1.val (s • x)) else 0)
    by_cases hb : decide (a.2 = 1) = b
    · by_cases htop0 : packet7C3UVProfile.cutoff P w.L N a.1.val = 0
      · have hh : nativeUVC3TopCutoff T top M a.1.val = 0 := by
          rw [← htop, ← packet7C3_uvCutoff_eq, hN]
          exact htop0
        have hz := packet7C3_scaleZeroCutoff_zero_of_topCutoff_zero T top M hM a.1.val hh
        simp [hb, htop0, nativeUVC3TopBandMultiplier, hh, hz]
      · simp only [hb, htop0, ne_eq, not_false_eq_true, and_self, ite_true, hphase, hcov, C]
        ring
    · simp [hb]
  have hsum : (∑ i : Fin (irDim d w.L), F (e ((irEquiv d w.L).symm i))) =
      ∑ a : R, F a := by
    rw [Fintype.sum_equiv (irEquiv d w.L).symm _ (fun a => F (e a)) (fun _ => rfl)]
    exact sum_image_of_vanishes e F hZero
  have hsum' : (∑ a : R, F a) =
      ∑ a : ReferenceDensityRetainedMode T hT (M+1), nativeUVC3TopBandMultiplier T top 0 M b a.val *
        Complex.exp (referenceDensityTorusRawFourierPhase T a.val (s • x)) := by
    change (∑ a : Bool × ReferenceDensityRetainedMode T hT (M+1), F a) = _
    rw [Fintype.sum_prod_type]
    cases b <;> simp [F]
  let read (z : ℤ) := (w.L : ℂ)⁻¹ ^ 4 * ∑ i : Fin (irDim (gmt20NativeUVRadius z) w.L),
    let a := (irEquiv (gmt20NativeUVRadius z) w.L).symm i
    if decide (a.2 = 1) = b ∧ packet7C3UVProfile.cutoff P w.L z a.1.val ≠ 0 then
      gmt20NativeUVCovariance P packet7C3UVProfile (packet7InitialRadius w.D) w.L z i *
        Complex.exp (-Complex.I * (dot (adaptedMode w.L a.1.val) x : ℂ))
    else 0
  change read (w.M : ℤ) = _
  rw [hN']
  dsimp only [read]
  rw [Finset.sum_congr rfl (fun i _ => hterm i), ← Finset.mul_sum, hsum, hsum',
    nativeUVC3TopSpatialBand]
  have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hL' : (w.L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr w.pos.ne'
  simp only [C, T, Complex.ofReal_mul]
  field_simp
  <;> ring

end TiltedIsing.Impl.RG.Weak51.FiniteWindow

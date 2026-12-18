-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentShellOneSeed
import all TiltedIsing.Impl.Reference.GMT17NativePreparedParentCanonicalTest
import all TiltedIsing.Impl.Reference.GMT17PrintedTreeValue
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineJoinedTrim
import TiltedIsing.Impl.RG.JetKernelOneStepZeroInput
import Mathlib.Tactic

/-! # Signed bare coefficients and contour addresses of the receiving seed -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

private theorem bareAddress_eq_of_geometry_ne_zero (e : BareEndpoint)
    (x : Fin (2 * (e.degree + 1)) → Position)
    (h : chartRootedGeometry e.sites x 0 ≠ 0) : printedBareAddress x = e := by
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨π, hπ⟩ := chartWordGeometry_match hi
  have hsites : (fun j => (x 0 - e.sites i) + e.sites (π j)) = x := funext hπ
  rw [← hsites]
  exact e.printedBareAddress_sites _ _

/-- Before contraction, the label at a shell-zero address retains the
one original contour's signed activity, translated site determinant
and exact incoming field factorial. -/
theorem printedPreparedBareTerm_value (a : ℝ) (e : BareEndpoint)
    (α : Fin (2 * (e.degree + 1)) → Fin 4)
    (x : Fin (2 * (e.degree + 1)) → Position) :
    let y := fun i => chartCellSite (α i) (x i)
    (printedPreparedBareTerm a e).value _ (fun i => (α i, JetMultiIndex.zero)) x =
      ((2 * (e.degree + 1)).factorial : ℂ) * e.activity a *
        chartRootedGeometry e.sites y 0 * ∏ i, chartCellWeight (α i) (x i) := by
  classical
  intro y
  have ha : plaquetteActivity (bareCoordinate a) = ((Real.exp a - 1 : ℝ) : ℂ) := by
    simp only [plaquetteActivity, bareCoordinate, Complex.ofReal_mul, Complex.ofReal_neg,
      Complex.ofReal_ofNat, neg_mul, neg_neg]
    ring
  change (if printedBareAddress y = e then
    (chartCellBare a).value _ (fun i => (α i, JetMultiIndex.zero)) x else 0) = _
  rw [chartCellBare_value a e.degree]
  rcases e with _ | ⟨b, m⟩
  · have hc : printedBareAddress y = .plaquette := by
      simp [printedBareAddress, BareEndpoint.degree]
    rw [ite_eq_left hc]
    change ((4 : ℕ).factorial : ℂ) * (2 * plaquetteActivity (bareCoordinate a) *
      chartRootedGeometry plaquetteOffset y 0) * _ =
        ((4 : ℕ).factorial : ℂ) * (2 * ((Real.exp a - 1 : ℝ) : ℂ)) *
          chartRootedGeometry plaquetteOffset y 0 * _
    rw [ha]
    ring
  · let e := BareEndpoint.contour b m
    have hg (c : Bool) (hc : chartRootedGeometry (BareEndpoint.contour c m).sites y 0 ≠ 0) :
        printedBareAddress y = .contour c m :=
      bareAddress_eq_of_geometry_ne_zero (.contour c m) y hc
    by_cases he : printedBareAddress y = e
    · rw [ite_eq_left he]
      change _ * (∑ c : Bool, ((-1 : ℂ) ^ (m + 3) *
        plaquetteActivity (bareCoordinate a) ^ (m + 2) * bondPrefactor c ^ (m + 3)) *
          chartRootedGeometry (BareEndpoint.contour c m).sites y 0) * _ = _
      rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ b)]
      · simp only [e, BareEndpoint.activity, ha]
        ring
      · intro c _ hc
        apply mul_eq_zero_of_right
        by_contra hn
        have hh := (hg c hn).symm.trans he
        exact hc (BareEndpoint.contour.inj hh).1
    · rw [ite_eq_right he]
      have hz : chartRootedGeometry e.sites y 0 = 0 := by
        by_contra hn
        exact he (bareAddress_eq_of_geometry_ne_zero e y hn)
      change 0 = _ * chartRootedGeometry e.sites y 0 * _
      rw [hz, mul_zero, zero_mul]

/-- Forget only the contraction choices at the top. A unary root
retains its one original bare contour and a branching root retains
the whole ordered tuple of contours. -/
@[expose] def printedPreparedTopTree (D : InfraredShellData) (a : ℝ) :
    (printedPreparedTopOutput D a).Ix → ShellTree 0
  | .inl e | .inr (.inl (_, e)) => ⟨0, fun _ => e⟩
  | .inr (.inr ⟨j, _, e⟩) => ⟨j + 1, e⟩

/-- Preparation and field normalization preserve the original ordered
contour address of every term in the shell-one seed. -/
@[expose] def printedPreparedShellOneTree (D : InfraredShellData) (a z₁ : ℝ) :
    (printedPreparedShellOneSeed D a z₁).Ix → ShellTree 0 :=
  printedPreparedTopTree D a

/-- The top budget gives an absolute summability bound on every fixed
printed seed fibre on a small bare interval and the prescribed ratio
bound. The test uses the original retained charge packets. -/
theorem printedPreparedShellOneFibre_summable (D : InfraredShellData) :
    ∃ r : ℝ, 0 < r ∧ ∀ (a z₁ : ℝ), |a| < r → |z₁| ≤ 1 / 96 →
      ∀ (d : ℕ) (q : Probe 1 (2 * (d + 1))) (τ : ShellTree 0),
      let S := printedPreparedShellOneSeed D a z₁
      Summable (fun i : {i : S.Ix // printedPreparedShellOneTree D a z₁ i = τ} =>
        ‖(S.term i.val).lowForm (2 * d) (preparedParentCellProbe D q)‖) := by
  obtain ⟨cap, b, hcap, hb, hseed⟩ := printedPreparedShellOneSeed_joinedMass D
  obtain ⟨A, r, _, hr, hseed⟩ := hseed cap b hcap le_rfl le_rfl
  refine ⟨r, hr, ?_⟩
  intro a z₁ ha hz d q τ S
  let t := infraredScale D 1
  have ht : 0 < t := div_pos D.dStar.property (by positivity)
  have hm : (∑' i, (S.term i).normAt cap b t) < ⊤ :=
    (ENNReal.tsum_le_tsum (fun i => wickNormAt_le_joinedNormAt
      (S.term i) cap b t hcap.le ht.le)).trans_lt
      ((hseed a z₁ ha hz).2.2.trans_lt ENNReal.ofReal_lt_top)
  have h : Summable (fun i => ‖(S.term i).lowForm (2 * d) (preparedParentCellProbe D q)‖) :=
    GMT17NativeShell.lowForm_sectorMass_bound S.term hcap.le (zero_lt_one.trans_le hb) ht hm
      (2 * d) (preparedParentCellProbe D q) (preparedParentCellProbe_summableFirst D (by omega) q)
  exact h.subtype _

/-- With bare input zero, the actual shell-one prepared seed agrees on
every signed printed inherited fibre. The independently prescribed
next quartic does not occur in this seed identity. -/
theorem printedPreparedShellOneFibre_hasSum_zeroBare (D : InfraredShellData)
    (z₁ : ℝ) (hz : |z₁| ≤ 1 / 96)
    (d : ℕ) (q : Probe 1 (2 * (d + 1))) (τ : ShellTree 0) :
    let S := printedPreparedShellOneSeed D 0 z₁
    let past : ShellHistory 0 := fun _ => (0, 0)
    HasSum
      (fun i : {i : S.Ix // printedPreparedShellOneTree D 0 z₁ i = τ} =>
        (S.term i.val).lowForm (2 * d) (preparedParentCellProbe D q))
      (printedPreparedFibreFactor (2 * (d + 1)) * ∑ γ : Fin (2 * (d + 1)) → Fin 4,
        ∑' p : τ.Positions 0, torusPairing (preparedParentChargeProbe q γ)
          (TreeWords.symbol ((τ.words 0 0 past 0 p).flatMap (prepareWord z₁)) d γ)) := by
  intro S past
  obtain ⟨cap, b, hcap, hb, hseed⟩ := printedPreparedShellOneSeed_joinedMass D
  obtain ⟨A, r, _, hr, hseed⟩ := hseed cap b hcap le_rfl le_rfl
  have hm := (hseed 0 z₁ (by simpa using hr) hz).2.2
  simp only [abs_zero, mul_zero, ENNReal.ofReal_zero, nonpos_iff_eq_zero] at hm
  let t := infraredScale D 1
  have ht : 0 < t := div_pos D.dStar.property (by positivity)
  have hzero (i : S.Ix) : S.term i = JetKernel.zero chartCellFermi := by
    apply JetKernel.ext_value
    funext n l x
    apply (S.term i).value_eq_zero_of_normAt_eq_zero cap b t (zero_lt_one.trans_le hb) ht
    exact le_antisymm ((wickNormAt_le_joinedNormAt _ cap b t hcap.le ht.le).trans
      ((ENNReal.le_tsum i).trans_eq hm)) bot_le
  have hsym (γ : Fin (2 * (d + 1)) → Fin 4) (p : τ.Positions 0) :
      TreeWords.symbol ((τ.words 0 0 past 0 p).flatMap (prepareWord z₁)) d γ =
        fun _ => 0 :=
    funext (((τ.words_zeroWeights 0 0 p).prepare z₁).symbol_eq_zero d γ)
  simp [hzero, JetKernel.lowForm, JetKernel.zero, hsym, torusPairing]

end TiltedIsing.Impl.Reference.GMT17Printed

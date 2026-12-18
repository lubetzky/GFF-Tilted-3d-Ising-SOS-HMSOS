-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVTaggedPathDisplacement
import TiltedIsing.Impl.RG.CommonSignedTreeTorusGrid
import Mathlib.Tactic

/-! # Folding the native compensator paths by their quotient displacement -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Lozenge Transfer Weak51

private theorem foldedPath_eq_characterAverage
    {A Q : Type*} [AddCommGroup Q] [Fintype Q] [DecidableEq Q] (p : A → Q) (f : A → ℂ)
    (hf : Summable (fun a => ‖f a‖)) (x : Q) :
    (Fintype.card Q : ℂ)⁻¹ * ∑ χ : AddChar Q ℂ, (∑' a, f a * χ (-p a)) * χ x =
      ∑' a, if p a = x then f a else 0 := by
  have hs (χ : AddChar Q ℂ) :
      Summable (fun a => (Fintype.card Q : ℂ)⁻¹ * (f a * χ (-p a)) * χ x) := by
    apply Summable.of_norm
    simp only [norm_mul, χ.norm_apply, mul_one]
    exact hf.mul_left _
  simp only [Finset.mul_sum]
  have hsum (χ : AddChar Q ℂ) :
      (Fintype.card Q : ℂ)⁻¹ * ((∑' a, f a * χ (-p a)) * χ x) =
        ∑' a, (Fintype.card Q : ℂ)⁻¹ * (f a * χ (-p a)) * χ x := by
    rw [tsum_mul_right, tsum_mul_left, mul_assoc]
  simp_rw [hsum]
  rw [← Summable.tsum_finsetSum (fun χ _ => hs χ)]
  apply tsum_congr
  intro a
  have hc : (Fintype.card Q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp_rw [mul_assoc, ← AddChar.map_add_eq_mul]
  rw [← Finset.mul_sum, ← Finset.mul_sum, AddChar.sum_apply_eq_ite]
  by_cases h : p a = x
  · simp [h, mul_comm (f a) (Fintype.card Q : ℂ), hc]
  · have hn : -p a + x ≠ 0 := by rw [neg_add_eq_sub]; exact sub_ne_zero.mpr (Ne.symm h)
    simp [h, hn]

private theorem foldedPath_weightedMass_le
    {A Q : Type*} [Fintype Q] [DecidableEq Q] (p : A → Q) (f : A → ℂ)
    (W : Q → ℝ) (M : A → ℝ) (hW : ∀ q, 1 ≤ W q)
    (hM : Summable M) (hbound : ∀ a, W (p a) * ‖f a‖ ≤ M a) :
    (∑ q, W q * ‖∑' a, if p a = q then f a else 0‖) ≤ ∑' a, M a := by
  let mass (q : Q) (a : A) := if p a = q then W q * ‖f a‖ else 0
  have hnonneg (a : A) : 0 ≤ M a :=
    (mul_nonneg (zero_le_one.trans (hW _)) (norm_nonneg _)).trans (hbound a)
  have hmass (q : Q) : Summable (mass q) :=
    hM.of_nonneg_of_le (fun a => by
      by_cases h : p a = q
      · simpa [mass, h] using mul_nonneg (zero_le_one.trans (hW q)) (norm_nonneg (f a))
      · simp [mass, h]) (fun a => by
      by_cases h : p a = q
      · simpa [mass, h] using hbound a
      · simpa [mass, h] using hnonneg a)
  have hf (q : Q) : Summable (fun a => ‖if p a = q then f a else 0‖) :=
    (hmass q).of_nonneg_of_le (fun _ => norm_nonneg _) (fun a => by
      by_cases h : p a = q
      · simpa [mass, h] using le_mul_of_one_le_left (norm_nonneg (f a)) (hW q)
      · simp [mass, h])
  calc
    _ ≤ ∑ q, ∑' a, mass q a := by
      apply Finset.sum_le_sum
      intro q _
      rw [show (∑' a, mass q a) = W q * ∑' a, ‖if p a = q then f a else 0‖ by
        rw [← tsum_mul_left]
        exact tsum_congr fun a => by by_cases h : p a = q <;> simp [mass, h]]
      exact mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm (hf q)) (zero_le_one.trans (hW q))
    _ = ∑' a, W (p a) * ‖f a‖ := by
      rw [← Summable.tsum_finsetSum (fun q _ => hmass q)]
      apply tsum_congr
      intro a
      simp [mass]
    _ ≤ ∑' a, M a :=
      (hM.of_nonneg_of_le (fun _ => mul_nonneg (zero_le_one.trans (hW _)) (norm_nonneg _))
        hbound).tsum_le_tsum hbound hM

/-- The spatial reserve of an ordered path pays the shortest quotient displacement. -/
theorem uvTaggedPath_quotientWeight_le
    (Γ : AddSubgroup Pt) {κ s : ℝ} (hκ : 0 ≤ κ) (hs : 0 ≤ s)
    (a : UVTaggedIntegratedPath) :
    Real.exp ((κ / Real.sqrt (Real.sqrt 2)) *
      Real.sqrt (s * infraredTorusDistance Γ (uvTaggedPathDisplacement a : Pt ⧸ Γ))) ≤
      jetKernelOneStepLineWeight κ s a.1 * ∏ i, jetKernelOneStepLineWeight κ s (a.2.2 i) := by
  let L (x : Pt) := Real.sqrt (s * ‖rgIntegerDisplacement x‖)
  have hsub (x y : Pt) : L (x+y) ≤ L x + L y := by
    have hadd : rgIntegerDisplacement (x+y) = rgIntegerDisplacement x + rgIntegerDisplacement y := by
      ext <;> simp [rgIntegerDisplacement]
    unfold L
    rw [hadd]
    exact (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (norm_add_le _ _) hs)).trans
      (by
        rw [mul_add]
        have hx := Real.sq_sqrt (mul_nonneg hs (norm_nonneg (rgIntegerDisplacement x)))
        have hy := Real.sq_sqrt (mul_nonneg hs (norm_nonneg (rgIntegerDisplacement y)))
        have hxy := Real.sq_sqrt (add_nonneg (mul_nonneg hs (norm_nonneg (rgIntegerDisplacement x)))
          (mul_nonneg hs (norm_nonneg (rgIntegerDisplacement y))))
        nlinarith [Real.sqrt_nonneg (s * ‖rgIntegerDisplacement x‖),
          Real.sqrt_nonneg (s * ‖rgIntegerDisplacement y‖),
          Real.sqrt_nonneg (s * ‖rgIntegerDisplacement x‖ + s * ‖rgIntegerDisplacement y‖),
          mul_nonneg (Real.sqrt_nonneg (s * ‖rgIntegerDisplacement x‖))
            (Real.sqrt_nonneg (s * ‖rgIntegerDisplacement y‖))])
  have hsum (u : Finset (Fin a.2.1)) :
      L (∑ i ∈ u, a.2.2 i) ≤ ∑ i ∈ u, L (a.2.2 i) := by
    induction u using Finset.induction_on with
    | empty => simp [L, rgIntegerDisplacement]
    | insert i u hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hsub _ _).trans (add_le_add_right ih _)
  let δ := uvTaggedPathDisplacement a
  have hl : infraredTorusDistance Γ (δ : Pt ⧸ Γ) ≤ Real.sqrt 2 * ‖rgIntegerDisplacement δ‖ :=
    (infraredTorusDistance_le_lift Γ δ).trans (momentumNorm_le_sqrt_two_mul_productNorm _)
  have hroot : Real.sqrt (s * infraredTorusDistance Γ (δ : Pt ⧸ Γ)) ≤
      Real.sqrt (Real.sqrt 2) * L δ := by
    refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hl hs)).trans_eq ?_
    rw [mul_left_comm, Real.sqrt_mul (Real.sqrt_nonneg _)]
  have hL : L δ ≤ L a.1 + ∑ i, L (a.2.2 i) :=
    (hsub a.1 _).trans (add_le_add_right (hsum Finset.univ) _)
  have hpos : 0 < Real.sqrt (Real.sqrt 2) := by positivity
  simp only [jetKernelOneStepLineWeight, ← Real.exp_sum, ← Real.exp_add, ← Finset.mul_sum,
    ← mul_add]
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ (κ / Real.sqrt (Real.sqrt 2)) * (Real.sqrt (Real.sqrt 2) * L δ) :=
      mul_le_mul_of_nonneg_left hroot (div_nonneg hκ hpos.le)
    _ = κ * L δ := by rw [← mul_assoc, div_mul_cancel₀ _ hpos.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hL hκ

/-- In each flavour the absorbed native line is the signed sum of the
ordered paths whose total displacement projects to the requested quotient
site. Its spatial mass is uniform on the closed compensator disc. -/
theorem uvTaggedIntegratedLine_fold_and_weightedMass_of_control
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (hO : S2PhysicalChart S.family S.member O) {M : ℝ}
    (hM : VacuumPlanarMemberInverseReserves (sourceFastSetup S.family S.member) O M)
    {κ s Ci Cg : ℝ}
    (C : JetKernelTreeShellControl (sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0)) κ s Ci Cg)
    (hscale : (sourceFastSetup S.family S.member).s0.val = 2*s)
    (hpar : ‖(sourceFastSetup S.family S.member).y‖ ≤ (sourceFastSetup S.family S.member).s0.val)
    (hsmall : 4*Ci*(sourceFastSetup S.family S.member).s0.val ≤ 1/2)
    (w : Fin 2) (z : ℂ) (hz : ‖z‖ ≤ 3/2) :
    let Γ := torusFirstStepModePeriodLattice T
    let Q := Pt ⧸ Γ
    let p (a : UVTaggedIntegratedPath) : Q := uvTaggedPathDisplacement a
    let f (a : UVTaggedIntegratedPath) := uvTaggedIntegratedPathWeight
      (sourceFastSetup S.family S.member) O w z a * G.flavorTwist O w (uvTaggedPathDisplacement a)
    let k (x : Q) := (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) : ℂ)⁻¹ *
      ∑ χ : AddChar Q ℂ, (let i := G.grid.symm (w,χ)
        physicalTorusUVIntegratedDiagonal G O 0 i / uvTaggedImageDenominator G S O z i) * χ x
    (∀ x, HasSum (fun a => if p a = x then f a else 0) (k x)) ∧
    (∑ x, Real.exp ((κ / Real.sqrt (Real.sqrt 2)) * Real.sqrt (s * infraredTorusDistance Γ x)) * ‖k x‖) ≤ 4*(Ci/s) := by
  intro Γ Q p f k
  let W (x : Q) := Real.exp ((κ / Real.sqrt (Real.sqrt 2)) * Real.sqrt (s * infraredTorusDistance Γ x))
  let L := jetKernelOneStepLineWeight κ s
  let m (a : UVTaggedIntegratedPath) :=
    ‖uvTaggedIntegratedPathWeight (sourceFastSetup S.family S.member) O w z a‖ *
      (L a.1 * ∏ j, L (a.2.2 j))
  have hτ (x : Pt) : ‖G.flavorTwist O w x‖ = 1 :=
    finiteVolumeBBFFlavorTwist_norm_eq_one O.shell.p (physicalTorusBoundary G)
      (fun x => by simp [physicalTorusBoundary, torusFirstStepOrientationCharacter_norm]) w x
  have hnorm (a : UVTaggedIntegratedPath) :
      ‖f a‖ = ‖uvTaggedIntegratedPathWeight (sourceFastSetup S.family S.member) O w z a‖ := by
    simp only [f, norm_mul, hτ, mul_one]
  have hW (x : Q) : 1 ≤ W x :=
    Real.one_le_exp (mul_nonneg (div_nonneg C.kappa_nonneg (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  have hbound (a : UVTaggedIntegratedPath) : W (p a) * ‖f a‖ ≤ m a := by
    rw [hnorm, mul_comm]
    exact mul_le_mul_of_nonneg_left
      (uvTaggedPath_quotientWeight_le Γ C.kappa_nonneg C.scale_pos.le a) (norm_nonneg _)
  have hsample (χ : AddChar Q ℂ) :
      Summable m ∧ (∑' a, m a) ≤ 4*(Ci/s) ∧
        HasSum (fun a => f a * χ (-p a))
          (physicalTorusUVIntegratedDiagonal G O 0 (G.grid.symm (w,χ)) /
            uvTaggedImageDenominator G S O z (G.grid.symm (w,χ))) := by
    have h := uvTaggedIntegratedPath_hasSum_of_control G S O hO hM C hscale hpar hsmall
      (G.grid.symm (w,χ)) z hz
    simpa only [m, f, p, L, Equiv.apply_symm_apply, mul_assoc] using h
  obtain ⟨hm, hb, _⟩ := hsample 1
  have habs : Summable (fun a => ‖f a‖) :=
    hm.of_nonneg_of_le (fun _ => norm_nonneg _) (fun a =>
      (le_mul_of_one_le_left (norm_nonneg _) (hW (p a))).trans (hbound a))
  have hk (x : Q) : k x = ∑' a, if p a = x then f a else 0 := by
    have hc : Fintype.card Q = Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) :=
      Fintype.card_congr (torusFirstStepModeQuotientEquiv T).toEquiv.symm
    unfold k
    rw [← hc]
    simp_rw [← (fun χ => (hsample χ).2.2.tsum_eq)]
    exact foldedPath_eq_characterAverage p f habs x
  have hsum (x : Q) : HasSum (fun a => if p a = x then f a else 0) (k x) := by
    let row (a : UVTaggedIntegratedPath) := if p a = x then f a else 0
    have hr (a : UVTaggedIntegratedPath) : ‖row a‖ ≤ ‖f a‖ := by
      by_cases h : p a = x
      · simp only [row, h, ite_true, le_rfl]
      · simpa only [row, h, ite_false, norm_zero] using norm_nonneg (f a)
    have hsr : Summable row := (habs.of_nonneg_of_le (fun a => norm_nonneg (row a)) hr).of_norm
    rw [hk]
    exact hsr.hasSum
  refine ⟨hsum, ?_⟩
  change (∑ x, W x * ‖k x‖) ≤ _
  simp only [hk]
  exact (foldedPath_weightedMass_le p f W m hW hm hbound).trans hb

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

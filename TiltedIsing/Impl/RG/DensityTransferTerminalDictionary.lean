-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module
public import TiltedIsing.Impl.RG.DensityTransferHistoryRouting
public import TiltedIsing.Impl.Reference.PlaneHistorySum
public import TiltedIsing.Impl.Reference.NativeSuccessorMixedOrder
public import TiltedIsing.Impl.Reference.NativeClosing
import TiltedIsing.Impl.Reference.PositionTorusWickTupleReadout
import TiltedIsing.Impl.Reference.NativeSuccessorVacuumExpansion
import TiltedIsing.Impl.Reference.NativeSuccessorVacuumSummation
import all TiltedIsing.Impl.Reference.SelectedCenteredConnected
public import TiltedIsing.Impl.RG.DensityTransferIndexedChildReadout
public import TiltedIsing.Impl.Reference.PositionSubsetHistoryReadout
import TiltedIsing.Impl.RG.ReferenceUVTorusShellBranchingWeights
import TiltedIsing.Impl.Reference.NativeCoefficientJetFourier
import TiltedIsing.Impl.Reference.PlaneHistoryDilation
import TiltedIsing.Impl.Reference.C3WardLabelledWeight
import Mathlib.Tactic

public section
namespace TiltedIsing.Impl.Reference.Packet7R1
open Classical MeasureTheory Metric TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann
open GMT20Parameters TwoBlock SiteCluster

@[expose] noncomputable def p8SlotCharge {r q : ℕ} (c L : ℝ)
    (b w : Fin q → Fin (r+1)) (B W : Fin q → Fin (irDim c L)) (v : Fin (r+1)) :=
  (∑ i, if b i = v then doubledModeMomentum c L (B i) else 0) -
  (∑ i, if w i = v then doubledModeMomentum c L (W i) else 0)

theorem p8Divergence_eq_of_match {r q : ℕ} (c L : ℝ)
    (b w : Fin q → Fin (r+1)) (B W : Fin q → Fin (irDim c L))
    (σ : Equiv.Perm (Fin q)) (h : ∀ i, B (σ i) = W i) :
    wickLineDivergence b w σ (doubledModeMomentum c L ∘ W) = p8SlotCharge c L b w B W := by
  funext v
  rw [wickLineDivergence, Finset.sum_sub_distrib, p8SlotCharge]
  apply congrArg (fun a : ℤ × ℤ => a - ∑ i, if w i = v then doubledModeMomentum c L (W i) else 0)
  exact Fintype.sum_equiv σ _ _ (fun i => by simp only [Function.comp_apply, h])

/-- Test an arbitrary joint assignment and divergence before summing the routes. -/
theorem p8Pair_tested_eq_histories {r q t : ℕ} {I : Type} [Fintype I]
    (c L : ℝ) (C : Fin (irDim c L) → ℂ)
    (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+t))
    (B W : I → Fin q → Fin (irDim c L)) (Z : I → (Fin (r+1) → ℤ × ℤ) → ℂ) :
    let b := A.blackVertex
    let w := A.whiteVertex
    (∑ σ : Equiv.Perm (Fin q),
      if h : (diracWickContractionGraph b w σ).reachableSetoid = ⊤ then
        p8Route c L b w σ h (fun l =>
          (∑ x, if W x = l ∧ ∀ i, B x (σ i) = W x i then
            Z x (wickLineDivergence b w σ (doubledModeMomentum c L ∘ l)) else 0) *
              A.wickSign * ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, C (l i))
      else 0) =
    ∑ x, Z x (p8SlotCharge c L b w (B x) (W x)) *
      ∑ H : JetKernelOneStepWickHistories b w,
        nativePositionHistoryDensity A ((Matrix.diagonal C).submatrix (B x) (W x))
          H.1.val H.2.val := by
  intro b w
  let M x := (Matrix.diagonal C).submatrix (B x) (W x)
  let z x := Z x (p8SlotCharge c L b w (B x) (W x))
  trans ∑ σ : Equiv.Perm (Fin q), ∑ x, z x * A.wickSign *
    (if (diracWickContractionGraph b w σ).reachableSetoid = ⊤ then
      gaussianMomentCoefficient (M x) σ else 0)
  swap
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.mul_sum, mul_assoc]
    exact congrArg (z x * ·) (nativePositionHistoryDensity_sum_eq A (M x)).symm
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases h : (diracWickContractionGraph b w σ).reachableSetoid = ⊤
  · rw [dite_eq_left h, p8Route_eq]
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold z M
    rw [ite_eq_left h, gaussianMomentCoefficient_diagonal_lines, Finset.sum_eq_single (W x)]
    · by_cases hx : ∀ i, B x (σ i) = W x i
      · rw [ite_eq_left hx, ite_eq_left ⟨rfl,hx⟩,
          p8Divergence_eq_of_match c L b w (B x) (W x) σ hx]
        ring
      · rw [ite_eq_right hx, ite_eq_right (fun he => hx he.2), mul_zero, zero_mul, zero_mul, zero_mul]
    · intro l _ hl
      rw [ite_eq_right (fun he => hl he.1.symm), zero_mul, zero_mul, zero_mul]
    · simp
  · rw [dite_eq_right h]
    symm
    exact Finset.sum_eq_zero fun x _ => by rw [ite_eq_right h, mul_zero]

theorem p8Pair_eq_histories {r n : ℕ} {I : Type} [Fintype I] {colour : Fin n → Bool}
    (c L : ℝ) (C : Fin (irDim c L) → ℂ)
    (a : GaussianOccurrenceFamily (Fin (r+1)) n) (E : BalancedWickChoice colour)
    (u : I → Fin n → Fin (irDim c L)) (z : I → ℂ) :
    let role := firstTreeChoiceRole colour E.val
    let f := balancedWickFamily a E
    let B x := u x ∘ firstTreeRoleBlackSlot role E.property
    let W x := u x ∘ firstTreeRoleWhiteSlot role E.property
    p8Pair c L C a E u z = ∑ x, z x *
      ∑ H : JetKernelOneStepWickHistories f.blackVertex f.whiteVertex,
        nativePositionHistoryDensity f ((Matrix.diagonal C).submatrix (B x) (W x))
          H.1.val H.2.val := by
  intro role f B W
  exact p8Pair_tested_eq_histories c L C f B W (fun x _ => z x)

theorem p8ScalarWord {m n : ℕ} (v : Fin n → GeneratorSpace m) :
    scalarPart (embedSplitModes m (ExteriorAlgebra.ιMulti ℂ n v)) =
      if n = 0 then 1 else 0 := by
  by_cases h : n = 0
  · subst n
    rw [ite_eq_left rfl, ExteriorAlgebra.ιMulti_zero_apply, map_one, scalarPart_one]
  · rw [ite_eq_right h]
    simp only [embedSplitModes, AlgHom.comp_apply, scalarPart_phiEmbed,
      ExteriorAlgebra.map_apply_ιMulti, algebraMapInv_eq_coord_empty]
    exact coord_ιMulti_eq_zero_of_card_ne _ (U := ∅) (by simpa using Ne.symm h)

/-- Use the mode enumeration on the original slots, including the external block. -/
@[expose] noncomputable def p8ModePick {r : ℕ} (f : Fin (r+1) → ℕ)
    {col : Fin (∑ i, f i) → Bool} (E : BalancedWickChoice col) :
    let role := firstTreeChoiceRole col E.val
    let q := firstTreeRoleCount role .fastBlack
    let t := firstTreeRoleCount role .external
    Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i) := by
  intro role q t
  let en : (Fin q ⊕ Fin q) ⊕ Fin t ≃ Fin (q+q+t) :=
    (Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin t))).trans finSumFinEquiv
  exact ((Equiv.sumAssoc (Fin q) (Fin q) (Fin t)).symm.trans en).trans
    ((firstTreeBalancedRoleEnum role E.property).trans finSigmaFinEquiv.symm)

theorem p8ModePick_spec {r : ℕ} (f : Fin (r+1) → ℕ)
    {col : Fin (∑ i, f i) → Bool} (E : BalancedWickChoice col) :
    let A := balancedWickFamily (orderedModeOccurrenceFamily f) E
    let role := firstTreeChoiceRole col E.val
    let pick := p8ModePick f E
    A.blackVertex = (fun i => (pick (.inl i)).1) ∧
    A.whiteVertex = (fun i => (pick (.inr (.inl i))).1) ∧
    (∀ i, pick (.inl i) = finSigmaFinEquiv.symm (firstTreeRoleBlackSlot role E.property i)) ∧
    (∀ i, pick (.inr (.inl i)) = finSigmaFinEquiv.symm (firstTreeRoleWhiteSlot role E.property i)) ∧
    (∀ i, pick (.inr (.inr i)) = finSigmaFinEquiv.symm (firstTreeRoleExternalSlot role E.property i)) :=
  ⟨rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- Expand the placed covariance in its actual line modes at fixed positions. -/
theorem p8PlacedDensity_eq_routes {r q t : ℕ}
    (c L : ℝ) (C : Fin (irDim c L) → ℂ)
    (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+t))
    (X Y : Fin q → Fin (irDim c L) → ℂ) :
    let K : Matrix (Fin q) (Fin q) ℂ := Matrix.of fun i j => ∑ l, X i l * C l * Y j l
    (∑ H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex,
      nativePositionHistoryDensity A K H.1.val H.2.val) =
    ∑ σ : Equiv.Perm (Fin q),
      if h : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤ then
        p8Route c L A.blackVertex A.whiteVertex σ h (fun l =>
          A.wickSign * ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ i, X (σ i) (l i) * C (l i) * Y i (l i))
      else 0 := by
  intro K
  rw [nativePositionHistoryDensity_sum_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  split_ifs with h
  · rw [p8Route_eq, gaussianMomentCoefficient, ← mul_assoc, ← Finset.mul_sum]
    simp only [K, Matrix.of_apply, Fintype.prod_sum]
  · exact mul_zero _

open TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- Use the two sources as the retained coordinates even at fermion degree zero. -/
theorem p8PlacedFourier {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ)
    (hz : ‖nativeStepRatio (packet7C3SelectedChart P i) g j‖ ≤ 1/2)
    {L : ℝ} (hL : 0 < L)
    [Fact (0 < (packet7InitialRadius (packet7C3SelectedChart P i) / 2) * L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * ((packet7InitialRadius (packet7C3SelectedChart P i) / 2) * L))]
    {r q t : ℕ} {f src : Fin (r+1) → ℕ}
    (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ k, Fin (f k))
    (hb : A.blackVertex = fun k => (pick (.inl k)).1)
    (hw : A.whiteVertex = fun k => (pick (.inr (.inl k))).1)
    (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
    (root : Fin (r+1)) (χ ψ : Fin q → Bool)
    (dirs : ∀ k, Fin (f k) → List (Fin 2)) (hd : ∀ k l, (dirs k l).length ≤ 2)
    (hf : ∀ k, Even (f k)) (ht : Even t)
    (keep : Fin 2 ≃ Σ k, Fin (src k))
    (U : ∀ k, VectorMeasure ((Fin (f k) ⊕ Fin (src k)) → ℝ × ℝ) ℂ)
    [∀ k, IsFiniteMeasure (U k).variation] (p : (Fin t ⊕ Fin 2) → ℝ × ℝ) :
    let D := packet7C3SelectedChart P i
    let T := packet7InitialRadius D/2*L
    let a : Fin t ⊕ Fin 2 := .inr 0
    let e (l : Fin t) : GeneratorSpace t := Pi.single (nativeCenteredRetainedGenerator l) 1
    let u := Finset.univ.image (@nativeCenteredRetainedGenerator t)
    let F (x : (Fin t ⊕ Fin 2) → ℝ × ℝ) := ∏ k, o4WardSamplingPhase (p k) (x k)
    let ν := nativePositionPlacedHistoryRow (nativePositionShellGeometryT D g j L)
      A pick H root χ ψ dirs keep a U 1
    let τ := referenceUV_coefficientProduct (fun k => referenceUV_restoreCoefficient T (U k))
    IsFiniteMeasure ν.variation ∧ p8IndexedFourierChildReadout ν p =
      ((T : ℂ)^2)⁻¹ * ∫ᵛ y, nativeMixedLabelledRestoredWordTest D g j L A e u
        H.1.val H.2.val pick χ ψ dirs keep a F y ∂[ContinuousLinearMap.mul ℝ ℂ; τ] := by
  intro D T a e u F ν τ
  obtain ⟨_, κ₀, _, hk, hHist⟩ := selectedPositionTorusHistory_weightedCoefficient P
  obtain ⟨coeff, he, hm, -⟩ := hHist i g j hz hL 0 le_rfl hk.le
    A e u pick χ ψ keep a dirs hd hb hw H hf ht root
  have hν : coeff U = ν := by
    rw [he U]
    exact congrArg _ (nativeCenteredRetainedWord_coord_eq_one t)
  obtain ⟨hfin, -, hTest⟩ := hm U
  have hF : Measurable F := Finset.measurable_prod _ (fun k _ =>
    (o4WardSamplingPhase_continuous (p k)).measurable.comp (measurable_pi_apply k))
  have hB (x) : ‖F x‖ ≤ 1 := by
    simp only [F, norm_prod, o4WardSamplingPhase_norm, Finset.prod_const_one, le_rfl]
  rw [← hν]
  exact ⟨hfin, hTest F hF 1 hB⟩

/-- A fixed tuple of restored inputs, before any sum over incoming rows. -/
theorem p8Graph_restored_eq_integral {r : ℕ} {f src : Fin (r+2) → ℕ}
    (c L T : ℝ) [Fact (0 < T)] (a : ℂ) (C : Fin (irDim c L) → ℂ)
    (β : ∀ i, Fin (f i) → Bool × Bool) (hf : ∀ i, Even (f i))
    (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation] :
    let V i := nativeSuccessorPairedJetWord c L T a (β i) (dirs i) (U i)
    let X (y : ∀ i, (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) (i : Fin (r+2)) :=
      ExteriorAlgebra.ιMulti ℂ (f i) (fun l =>
        nativeOrdinaryOccurrenceJet c L T a (β i l) ((dirs i l).map ![(1,0),(0,1)]) (y i (.inl l)))
    let μ := referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient T (U i))
    p8Graph c L C r (n := r+1) V scalarPart =
      (r.factorial : ℂ)⁻¹ * ∫ᵛ y, scalarPart (phiEmbed
        (gaussianCovarianceJointCumulant (Matrix.diagonal C) (fun i => splitAlg (substitute (X y i)))))
        ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  intro V X μ
  have hV (i) : parityMap _ (V i) = V i := by
    apply (basis _).ext_elem
    intro S
    change (basis _).coord S (parityMap _ (V i)) = (basis _).coord S (V i)
    rw [coord_parityMap]
    by_cases hs : S.card = f i
    · rw [hs, (hf i).neg_one_pow, one_mul]
    · rw [show (basis _).coord S (V i) = 0 from
        nativeSuccessorPairedJetWord_coord_eq_zero_of_card_ne c L T a (β i) (dirs i) (U i) hs,
        mul_zero]
  rw [← p8Graph_eq _ _ _ _ V hV, map_smul, map_smul, smul_eq_mul]
  exact congrArg ((r.factorial : ℂ)⁻¹ * ·)
    (nativeMixedPairedJetWords_cumulant_eq_integral c L T a β dirs U (Matrix.diagonal C) scalarPart)

open Finset Set in
theorem p8Rho_eq_one_of_majorant_and_testedWard {ι : Type*}
    {D : ι → AdaptedInfraredCutoffData} {r R : ℝ} (hR : 0 < R)
    {rho : ι → ℤˣ → ℂ → ℂ}
    (hR1 : Packet7C3NativeOneSourceComplexDisc D r rho)
    (uv A : ι → ℤˣ → ℂ → (ℝ × ℝ) → ℂ)
    (S : ι → ℤˣ → ℂ → ℕ → (ℝ × ℝ) → ℂ)
    (hUV : ∀ i w g, g ∈ ball (0 : ℂ) r → ContinuousOn (uv i w g) (ball 0 R))
    (hShell : ∀ i w g, g ∈ ball (0 : ℂ) r → ∀ j, ContinuousOn (S i w g j) (ball 0 R))
    (hMark : ∀ i w g, g ∈ ball (0 : ℂ) r → ‖rho i w g‖ < 1 →
      ∃ B : ℝ, 0 ≤ B ∧ ∀ j p, p ∈ ball 0 R → ‖S i w g j p‖ ≤
        B * (decay (1 / 4) ^ j +
          ∑ t ∈ range (j + 1), decay (1 / 4) ^ (j - t) * ‖rho i w g‖ ^ t))
    (hTestedWard : ∀ i w g, g ∈ ball (0 : ℂ) r →
      ContinuousOn (A i w g) (ball 0 R) ∧ A i w g 0 ≠ 0 ∧
        TestedShellWardIdentity R (((w : ℤˣ) : ℤ) : ℝ) (uv i w g) (S i w g) (A i w g)) :
    ∀ i w, EqOn (rho i w) (fun _ => 1) (ball 0 r) := by
  obtain ⟨hr, ⟨_, _, hsource⟩, _, _⟩ := hR1
  intro i w
  have hz : rho i w 0 = 1 := by
    have h := ((hsource (i,w)).2.2.2 0 (mem_ball_self hr)).2.2.1
    simpa [norm_le_zero_iff, sub_eq_zero] using h
  refine rho_eq_one_of_norm_ge_one hr (hsource (i,w)).1 hz (fun g hg => ?_)
  by_contra! hlt
  obtain ⟨B, _, hB⟩ := hMark i w g hg hlt
  have hs := continuousOn_scalar_of_marked_majorant (norm_nonneg _) hlt (hShell i w g hg) hB
  obtain ⟨hA, hA0, hWard⟩ := hTestedWard i w g hg
  have hTested := hWard.of_summable_majorant (hUV i w g hg) (hShell i w g hg)
    ((summable_marked_scalar_majorant (norm_nonneg _) hlt).mul_left B) hB
  have hw : ((((w : ℤˣ) : ℤ) : ℝ)) ≠ 0 := by exact_mod_cast Units.ne_zero w
  exact not_testedWardIdentity_of_continuous hR hw ((hUV i w g hg).add hs) hA hA0 hTested

/-- Restrict each placed endpoint to its assigned mode, keeping the charge test. -/
theorem p8Pair_projected {r q t : ℕ} {I : Type} [Fintype I]
    (c L : ℝ) (C : Fin (irDim c L) → ℂ)
    (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+t))
    (B W : I → Fin q → Fin (irDim c L)) (Z : I → (Fin (r+1) → ℤ × ℤ) → ℂ)
    (X Y : I → Fin q → ℂ) :
    let b := A.blackVertex
    let w := A.whiteVertex
    let M x := (Matrix.diagonal C).submatrix (B x) (W x)
    let K x := Matrix.of fun i j => X x i * Y x j * M x i j
    (∑ σ : Equiv.Perm (Fin q),
      if h : (diracWickContractionGraph b w σ).reachableSetoid = ⊤ then
        p8Route c L b w σ h (fun l =>
          (∑ x, if W x = l ∧ ∀ i, B x (σ i) = W x i then
            Z x (wickLineDivergence b w σ (doubledModeMomentum c L ∘ l)) *
              ((∏ i, X x i) * ∏ i, Y x i) else 0) *
              A.wickSign * ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, C (l i))
      else 0) =
    ∑ x, Z x (p8SlotCharge c L b w (B x) (W x)) *
      ∑ H : JetKernelOneStepWickHistories b w,
        nativePositionHistoryDensity A (K x) H.1.val H.2.val := by
  intro b w M K
  refine (p8Pair_tested_eq_histories c L C A B W
    (fun x d => Z x d * ((∏ i, X x i) * ∏ i, Y x i))).trans ?_
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mul_assoc]
  apply congrArg (Z x (p8SlotCharge c L b w (B x) (W x)) * ·)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun H _ =>
    (nativePositionHistoryDensity_occurrenceFactors A (M x) H.1.val H.2.val (X x) (Y x)).symm

/-- At each restored tuple the wrapped test factors out of the entire signed route. -/
theorem p8PlacedWord_eq_routes {r q t : ℕ} {f src : Fin (r+1) → ℕ}
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ k, Fin (f k))
    (χ ψ : Fin q → Bool) (dirs : ∀ k, Fin (f k) → List (Fin 2))
    (keep : Fin 2 ≃ Σ k, Fin (src k))
    (F : ((Fin t ⊕ Fin 2) → ℝ × ℝ) → ℂ)
    (y : ∀ k, (Fin (f k) ⊕ Fin (src k)) → ℝ × ℝ) :
    let c := packet7InitialRadius D
    let T := c / 2 * L
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let C := nativeReceivingCovariance D g L j
    let e (l : Fin t) : GeneratorSpace t := Pi.single (nativeCenteredRetainedGenerator l) 1
    let u := Finset.univ.image (@nativeCenteredRetainedGenerator t)
    let o : Fin t ⊕ Fin 2 := .inr 0
    let pos k := y (pick k).1 (.inl (pick k).2)
    let out := Sum.elim (pos ∘ Sum.inr ∘ Sum.inr) (fun l => y (keep l).1 (.inr (keep l).2))
    let dir k := (dirs (pick k).1 (pick k).2).map (![(1,0),(0,1)] : Fin 2 → ℝ × ℝ)
    let X i l := nativeOrdinaryOccurrenceJet c L T a (χ i,true)
      (dir (.inl i)) (pos (.inl i)) (phiIdx l false)
    let Y i l := nativeOrdinaryOccurrenceJet c L T a (ψ i,false)
      (dir (.inr (.inl i))) (pos (.inr (.inl i))) (phiIdx l true)
    (∑ H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex,
      nativeMixedLabelledRestoredWordTest D g j L A e u H.1.val H.2.val pick χ ψ dirs keep o F y) =
    (referenceUV_liftSign (referenceUV_wrapImages T o out) * F (referenceUV_wrapReanchor T o out)) *
      ∑ σ : Equiv.Perm (Fin q),
        if h : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤ then
          p8Route c L A.blackVertex A.whiteVertex σ h (fun l =>
            A.wickSign * ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, X (σ i) (l i) * C (l i) * Y i (l i))
        else 0 := by
  intro c T a C e u o pos out dir X Y
  have hr := p8PlacedDensity_eq_routes c L C A X Y
  dsimp only at hr
  rw [← hr, Finset.mul_sum]
  refine Finset.sum_congr rfl fun H _ => ?_
  unfold nativeMixedLabelledRestoredWordTest
  simp only [referenceUV_markedDensity_eq_nativePositionHistoryDensity,
    e, u, nativeCenteredRetainedWord_coord_eq_one, mul_one]
  <;> rfl

theorem p8HistoryCount {r q : ℕ} (b w : Fin q → Fin (r+2)) :
    4^(r+2) * Nat.card (JetKernelOneStepWickHistories b w) ≤
      r.factorial * ∏ v, 4^(Nat.card {i : Fin q ⊕ Fin q // Sum.elim b w i = v}) := by
  exact (Nat.mul_le_mul_left _ (jetKernelOneStep_wick_histories_card_le b w)).trans
    (referenceUV_wickTree_assignments_four_vertex_reserve _ (by omega))

/-- With no exterior fermions, the two opposite periodic source tests
survive wrapping and depend on the separation from source zero. -/
theorem p8TerminalSourceTest_wrap (T : ℝ) [Fact (0 < T)] (n : ℤ × ℤ)
    (x : (Fin 0 ⊕ Fin 2) → ℝ × ℝ) :
    let p := packet7C3WardPeriodicMode T n
    let F (y : (Fin 0 ⊕ Fin 2) → ℝ × ℝ) :=
      o4WardSamplingPhase (-p) (y (.inr 0)) * o4WardSamplingPhase p (y (.inr 1))
    let a : Fin 0 ⊕ Fin 2 := .inr 0
    referenceUV_liftSign (referenceUV_wrapImages T a x) *
      F (referenceUV_wrapReanchor T a x) = F x := by
  intro p F a
  have hImage (k : ℤ × ℤ) :
      o4WardSamplingPhase p (referenceUV_imageDisplacement T k) = 1 := by
    have hT : T ≠ 0 := (Fact.out : 0 < T).ne'
    have hPair : momentumPairing p (referenceUV_imageDisplacement T k) =
        (n.1 * k.1 + n.2 * k.2 : ℤ) * (2 * Real.pi) := by
      simp only [p, packet7C3WardPeriodicMode, referenceUV_imageDisplacement,
        momentumPairing, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        Int.cast_add, Int.cast_mul]
      field_simp
      <;> ring
    rw [o4WardSamplingPhase, hPair]
    push_cast
    rw [show Complex.I * ((↑n.1 * ↑k.1 + ↑n.2 * ↑k.2) * (2 * ↑Real.pi)) =
        (↑(n.1 * k.1 + n.2 * k.2) : ℂ) * (2 * ↑Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I]
  have hAnchor : referenceUV_wrapReanchor T a x a = 0 := by
    change referenceUV_squareCellLift T (referenceUV_toSquareTorus T (x a - x a)) = 0
    rw [sub_self]
    exact referenceUV_squareCellLift_zero T
  have hOther : o4WardSamplingPhase p (referenceUV_wrapReanchor T a x (.inr 1)) =
      o4WardSamplingPhase p (x (.inr 1) - x a) := by
    rw [referenceUV_wrapReanchor_apply_eq_add_image, o4WardSamplingPhase_add, hImage, mul_one]
  dsimp only [F]
  rw [show referenceUV_liftSign (referenceUV_wrapImages T a x) = 1 by
    simp [referenceUV_liftSign], one_mul]
  change o4WardSamplingPhase (-p) (referenceUV_wrapReanchor T a x a) *
      o4WardSamplingPhase p (referenceUV_wrapReanchor T a x (.inr 1)) = _
  rw [hAnchor, show o4WardSamplingPhase (-p) 0 = 1 by
    simp [o4WardSamplingPhase, momentumPairing], one_mul, hOther, sub_eq_add_neg,
    o4WardSamplingPhase_add, o4WardSamplingPhase_neg, mul_comm]

end TiltedIsing.Impl.Reference.Packet7R1
end

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedCenteredPinnedPair
import all TiltedIsing.Impl.Reference.C3WardVacuumDilation
import all TiltedIsing.Impl.Reference.C3AnnularPositiveSeries
import all TiltedIsing.Impl.Reference.FreeRun
import TiltedIsing.Impl.Reference.SelectedCenteredWordReadout
import all TiltedIsing.Impl.RG.ReferenceUVTorusCoefficientMeasures
import TiltedIsing.Impl.RG.ReferenceUVTorusShellPlacementIntegrability
import Mathlib.Tactic

/-! # Haar pinning of an occupied history on the centered native pencil -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The tested contraction of one occupied history before pinning.
The slot equivalence lists its contracted black slots, contracted white
slots and two retained slots. A constant Wick sign can be multiplied
back into the pairing after pinning. -/
@[expose] noncomputable def nativeCenteredOccupiedHistoryTest
    {n m : ℕ} {f : Fin (n+1) → ℕ}
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (L : ℝ)
    (j : ℕ) (x : (ℝ × ℝ) × (ℝ × ℝ)) (τ : ℂ)
    (S : Finset (ForestPair (Fin (n+1)))) (H : ContractionHistory m S.toList.length)
    (pick : Fin m ⊕ (Fin m ⊕ Fin 2) ≃ Σ i, Fin (f i))
    (χ ψ : Fin m → Bool) (β : Fin 2 → Bool × Bool)
    (y : ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ) : ℂ :=
  let c := packet7InitialRadius D
  let s := c/2
  let T := s*L
  let a : ℂ := (Real.sqrt (s^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
  let pos k := y (pick k).1 (.inl (pick k).2)
  let C := Matrix.of fun p q => ∑ l,
    packet7C3RetainedPositionProbe c L T a (χ p,true) (pos (.inl p)) (phiIdx l false) *
      (nativeReceivingCovariance D g L j l * (1 + τ * nativeCenteredCovarianceDirection D g w L j x l)) *
      packet7C3RetainedPositionProbe c L T a (ψ q,false) (pos (.inr (.inl q))) (phiIdx l true)
  let R := nativeOutgoingProbe D g w L (j+1) (ExteriorAlgebra.ιMulti ℂ 2
    (fun l => packet7C3RetainedPositionProbe c L T a (β l) (pos (.inr (.inr l)))))
  let bv p := (pick (.inl p)).1
  let wv q := (pick (.inr (.inl q))).1
  R * ((∫ p in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
    (wickResidualMatrix S bv wv C p H).det) * contractionCovarianceProduct C H)

private theorem occupiedHistory_continuous
    {n m : ℕ} {f : Fin (n+1) → ℕ}
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (L : ℝ)
    (j : ℕ) (x : (ℝ × ℝ) × (ℝ × ℝ)) (τ : ℂ)
    (S : Finset (ForestPair (Fin (n+1)))) (hS : S ∈ wickSpanningTrees)
    (H : ContractionHistory m S.toList.length)
    (pick : Fin m ⊕ (Fin m ⊕ Fin 2) ≃ Σ i, Fin (f i))
    (χ ψ : Fin m → Bool) (β : Fin 2 → Bool × Bool) :
    Continuous (nativeCenteredOccupiedHistoryTest D g w L j x τ S H pick χ ψ β) := by
  classical
  let c := packet7InitialRadius D
  let s := c/2
  let T := s*L
  let a : ℂ := (Real.sqrt (s^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
  let Y := ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ
  let pos (k : Fin m ⊕ (Fin m ⊕ Fin 2)) (y : Y) := y (pick k).1 (.inl (pick k).2)
  have hpos (k : Fin m ⊕ (Fin m ⊕ Fin 2)) : Continuous (pos k) :=
    (continuous_apply _).comp (continuous_apply _)
  let C (y : Y) := Matrix.of fun p q => ∑ l,
    packet7C3RetainedPositionProbe c L T a (χ p,true) (pos (.inl p) y) (phiIdx l false) *
      (nativeReceivingCovariance D g L j l * (1 + τ * nativeCenteredCovarianceDirection D g w L j x l)) *
      packet7C3RetainedPositionProbe c L T a (ψ q,false) (pos (.inr (.inl q)) y) (phiIdx l true)
  let X (l : Fin 2) (y : Y) :=
    packet7C3RetainedPositionProbe c L T a (β l) (pos (.inr (.inr l)) y)
  let bv p := (pick (.inl p)).1
  let wv q := (pick (.inr (.inl q))).1
  have hC (p q : Fin m) : Continuous (fun y => C y p q) := by
    simp only [C, Matrix.of_apply]
    apply continuous_finsetSum
    intro l _
    exact (((continuous_apply (phiIdx l false)).comp
      ((retainedPositionProbe_continuous c L T a _).comp (hpos _))).mul continuous_const).mul
      ((continuous_apply (phiIdx l true)).comp
        ((retainedPositionProbe_continuous c L T a _).comp (hpos _)))
  let read := nativeOutgoingProbe D g w L (j+1)
  let O (y : Y) := read (ExteriorAlgebra.ιMulti ℂ 2 (fun l => X l y))
  have hR : Continuous O := by
    let B := Pi.basisFun ℂ (Fin (2*irDim c L))
    let X' (l : Fin 2) (y : Y) := phiGen (X l y)
    let R := (read.comp (phiEmbed (m := irDim c L)).toLinearMap).compMultilinearMap
      (ExteriorAlgebra.ιMulti ℂ 2 (M := GeneratorSpace (irDim c L))).toMultilinearMap
    have hX' (l : Fin 2) : Continuous (X' l) :=
      phiGen.continuous_of_finiteDimensional.comp
        ((retainedPositionProbe_continuous c L T a _).comp (hpos _))
    have hO (y : Y) : O y = R (fun l => X' l y) := by
      change read (ExteriorAlgebra.ιMulti ℂ 2 (fun l => X l y)) =
        read (ExteriorAlgebra.map phiEmbedGen (ExteriorAlgebra.ιMulti ℂ 2 (fun l => X' l y)))
      rw [ExteriorAlgebra.map_apply_ιMulti]
      congr 2
      exact funext fun l => (nativeCentered_phiEmbedGen_retainedProbe c L T a
        (β l) (pos (.inr (.inr l)) y)).symm
    have hExpand (y : Y) : R (fun l => X' l y) =
        ∑ v : Fin 2 → Fin (2*irDim c L), (∏ l, B.coord (v l) (X' l y)) •
          R (fun l => B (v l)) := by
      conv_lhs => rw [← funext (fun l : Fin 2 => B.sum_repr (X' l y))]
      simp only [R.map_sum, R.map_smul_univ, Module.Basis.coord_apply]
    rw [show O = _ from funext hO]
    simp_rw [hExpand]
    exact continuous_finsetSum _ fun v _ =>
      (continuous_finsetProd _ fun l _ =>
        (B.coord (v l)).continuous_of_finiteDimensional.comp (hX' l)).smul continuous_const
  change Continuous (fun y : Y => O y *
    ((∫ p in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
      (wickResidualMatrix S bv wv (C y) p H).det) * contractionCovarianceProduct (C y) H))
  refine hR.mul (Continuous.mul ?_ (referenceUV_continuous_covarianceProduct C hC H))
  apply continuous_parametric_integral_of_continuous _ isCompact_Icc
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i k
  unfold wickResidualMatrix
  exact (Complex.continuous_ofReal.comp
    (((continuous_forestInterpolation (wickSpanningTrees_isTree hS).isAcyclic _ _).comp
      (continuous_forestEdgeParameters _ _ S)).comp continuous_snd)).mul
        ((hC _ _).comp continuous_fst)

private theorem occupiedHistory_images
    {n m : ℕ} {f : Fin (n+1) → ℕ}
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (L : ℝ) (hL : 0 < L)
    (j : ℕ) (x : (ℝ × ℝ) × (ℝ × ℝ)) (τ : ℂ)
    (S : Finset (ForestPair (Fin (n+1)))) (H : ContractionHistory m S.toList.length)
    (pick : Fin m ⊕ (Fin m ⊕ Fin 2) ≃ Σ i, Fin (f i))
    (χ ψ : Fin m → Bool) (β : Fin 2 → Bool × Bool)
    (y : ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ) (k : ∀ i, Fin (f i) → ℤ × ℤ) :
    let T := (packet7InitialRadius D/2)*L
    let F := nativeCenteredOccupiedHistoryTest D g w L j x τ S H pick χ ψ β
    F (fun i l => match l with
      | .inl l => y i (.inl l) + referenceUV_imageDisplacement T (k i l)
      | .inr l => Fin.elim0 l) =
      (∏ i, ∏ l, referenceDensityTorusImageSign (k i l)) * F y := by
  intro T F
  let image p := k (pick p).1 (pick p).2
  let pos p := y (pick p).1 (.inl (pick p).2)
  let e (p : Σ i, Fin (f i)) := referenceDensityTorusImageSign (k p.1 p.2)
  have hProd :
      ((∏ i, referenceDensityTorusImageSign (image (.inl i))) *
        ∏ i, referenceDensityTorusImageSign (image (.inr (.inl i)))) *
        (∏ i, referenceDensityTorusImageSign (image (.inr (.inr i)))) =
      ∏ i, ∏ l, referenceDensityTorusImageSign (k i l) := by
    calc
      _ = ∏ p : Fin m ⊕ (Fin m ⊕ Fin 2), e (pick p) := by
        rw [Fintype.prod_sum_type, Fintype.prod_sum_type, mul_assoc]
      _ = _ := (pick.prod_comp e).trans
        (Fintype.prod_sigma' (fun i l => referenceDensityTorusImageSign (k i l)))
  rw [← hProd]
  exact nativeCenteredPairHistory_add_images D g w L hL j x τ S H
    (fun p => (pick (.inl p)).1) (fun p => (pick (.inr (.inl p))).1)
    χ ψ (pos ∘ Sum.inl) (pos ∘ Sum.inr ∘ Sum.inl) β (pos ∘ Sum.inr ∘ Sum.inr)
    (image ∘ Sum.inl) (image ∘ Sum.inr ∘ Sum.inl) (image ∘ Sum.inr ∘ Sum.inr)

private theorem occupiedHistory_translate
    {n m : ℕ} {f : Fin (n+1) → ℕ}
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (L : ℝ) (hL : 0 < L)
    (j : ℕ) (x : (ℝ × ℝ) × (ℝ × ℝ)) (τ : ℂ)
    (hn : ((0 : ℤ), (0 : ℤ)) ∈ irModes (packet7InitialRadius D) L)
    (S : Finset (ForestPair (Fin (n+1)))) (H : ContractionHistory m S.toList.length)
    (pick : Fin m ⊕ (Fin m ⊕ Fin 2) ≃ Σ i, Fin (f i))
    (χ ψ : Fin m → Bool) (β : Fin 2 → Bool × Bool)
    (y : ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ) (z : ℝ × ℝ) :
    let F := nativeCenteredOccupiedHistoryTest D g w L j x τ S H pick χ ψ β
    F (fun i l => y i l + z) = F y := by
  intro F
  let c := packet7InitialRadius D
  let s := c/2
  let T := s*L
  let a : ℂ := (Real.sqrt (s^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
  let u (p : Fin m) := y (pick (.inl p)).1 (.inl (pick (.inl p)).2)
  let v (q : Fin m) := y (pick (.inr (.inl q))).1 (.inl (pick (.inr (.inl q))).2)
  let o (i : Fin 2) := y (pick (.inr (.inr i))).1 (.inl (pick (.inr (.inr i))).2)
  let K (u v : Fin m → ℝ × ℝ) : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun p q => ∑ l,
    packet7C3RetainedPositionProbe c L T a (χ p,true) (u p) (phiIdx l false) *
      (nativeReceivingCovariance D g L j l * (1 + τ * nativeCenteredCovarianceDirection D g w L j x l)) *
      packet7C3RetainedPositionProbe c L T a (ψ q,false) (v q) (phiIdx l true)
  let R (o : Fin 2 → ℝ × ℝ) := nativeOutgoingProbe D g w L (j+1) (ExteriorAlgebra.ιMulti ℂ 2
    (fun i => packet7C3RetainedPositionProbe c L T a (β i) (o i)))
  let J (C : Matrix (Fin m) (Fin m) ℂ) :=
    (∫ p in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
      (wickResidualMatrix S (fun p => (pick (.inl p)).1)
        (fun q => (pick (.inr (.inl q))).1) C p H).det) * contractionCovarianceProduct C H
  change R (fun i => o i + z) * J (K (fun i => u i + z) (fun i => v i + z)) = R o * J (K u v)
  have hR : R (fun i => o i + z) = R o :=
    nativeOutgoingProbe_retainedPair_translate D g w hL j hn β o z
  have hK : K (fun i => u i + z) (fun i => v i + z) = K u v := by
    apply Matrix.ext
    intro p q
    simp only [K, Matrix.of_apply]
    have h₁ := nativeCenteredRetainedProbe_contract D g w hL j x τ (χ p) (ψ q) (u p+z) (v q+z)
    have h₂ := nativeCenteredRetainedProbe_contract D g w hL j x τ (χ p) (ψ q) (u p) (v q)
    dsimp only at h₁ h₂
    rw [h₁, h₂, add_sub_add_right_eq_sub]
  rw [hR, hK]

/-- One actual occupied history paired with the restored ordinary
coefficients equals the pairing on the units of the C.3 restart with
one vertex fixed. The squared period multiplies the outgoing pair
test inside the pinned integral. -/
theorem nativeCenteredOccupiedHistory_pair_eq_pinned
    {n m : ℕ} {f : Fin (n+1) → ℕ} (hEven : ∀ i, Even (f i))
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (L : ℝ) (hL : 0 < L)
    (j : ℕ) (x : (ℝ × ℝ) × (ℝ × ℝ)) (τ : ℂ)
    [Fact (0 < (packet7InitialRadius D/2)*L)]
    (hn : ((0 : ℤ), (0 : ℤ)) ∈ irModes (packet7InitialRadius D) L)
    (S : Finset (ForestPair (Fin (n+1)))) (hS : S ∈ wickSpanningTrees)
    (H : ContractionHistory m S.toList.length)
    (pick : Fin m ⊕ (Fin m ⊕ Fin 2) ≃ Σ i, Fin (f i))
    (χ ψ : Fin m → Bool) (β : Fin 2 → Bool × Bool) (root : Fin (n+1))
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation] :
    let T := (packet7InitialRadius D/2)*L
    let F := nativeCenteredOccupiedHistoryTest D g w L j x τ S H pick χ ψ β
    let I := {i : Fin (n+1) // i ≠ root}
    let Z (z : I → ReferenceUVSquareTorus T) (i : Fin (n+1)) :=
      referenceUV_squareCellLift T (if hi : i ≠ root then z ⟨i, hi⟩ else 0)
    let M := ContinuousLinearMap.mul ℝ ℂ
    (∫ᵛ y, F y ∂[M; referenceUV_coefficientProduct
      (fun i => referenceUV_restoreCoefficient T (U i))]) =
      ∫ᵛ y, (∫ z, (T : ℂ)^2 * F (fun i l => y i l + Z z i)
        ∂Measure.pi (fun _ : I => (volume : Measure (ReferenceUVSquareTorus T))))
        ∂[M; referenceUV_coefficientProduct U] := by
  classical
  intro T F
  let Y := ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ
  have hT : 0 < T := mul_pos (half_pos (packet7Radius_pos D)) hL
  have hF : Continuous F := occupiedHistory_continuous D g w L j x τ S hS H pick χ ψ β
  let images := occupiedHistory_images D g w L hL j x τ S H pick χ ψ β
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Y) (T/2)).bddAbove_image hF.norm.continuousOn
  have hBound (y : Y) : ‖F y‖ ≤ B := by
    let y₀ (i : Fin (n+1)) (l : Fin (f i) ⊕ Fin 0) :=
      referenceUV_squareCellLift T (referenceUV_toSquareTorus T (y i l))
    let k (i : Fin (n+1)) (l : Fin (f i)) := referenceUV_liftImageIndex T (y i (.inl l)) (y₀ i (.inl l))
    have hLift : y₀ = fun i l => match l with
        | .inl l => y i (.inl l) + referenceUV_imageDisplacement T (k i l)
        | .inr l => Fin.elim0 l := by
      funext i l
      cases l with
      | inl l =>
        exact referenceUV_add_image_of_quotient_eq T _ _ (referenceUV_squareCellLift_quotient T _)
      | inr l => exact Fin.elim0 l
    have he : ‖F y₀‖ = ‖F y‖ := by
      have hImage := images y k
      change F (fun i l => match l with
        | .inl l => y i (.inl l) + referenceUV_imageDisplacement T (k i l)
        | .inr l => Fin.elim0 l) =
          (∏ i, ∏ l, referenceDensityTorusImageSign (k i l)) * F y at hImage
      rw [hLift, hImage, norm_mul, norm_prod]
      have hsign (p : ℤ × ℤ) : ‖referenceDensityTorusImageSign p‖ = 1 := by
        have hs := congrArg norm (referenceUV_imageSign_sq p)
        rw [norm_pow, norm_one] at hs
        nlinarith [norm_nonneg (referenceDensityTorusImageSign p)]
      simp only [norm_prod, hsign, Finset.prod_const_one, one_mul]
    rw [← he]
    refine hB ⟨y₀, ?_, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i =>
      (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun l => ?_
    simpa only [Metric.mem_closedBall, dist_zero_right] using
      referenceUV_squareCellLift_mem_closedBall T (referenceUV_toSquareTorus T (y i l))
  exact centeredHistory_pair_eq_pinned hEven T hT root U F hF.measurable B hBound images
    (occupiedHistory_translate D g w L hL j x τ hn S H pick χ ψ β)

end TiltedIsing.Impl.Reference.Packet7R1

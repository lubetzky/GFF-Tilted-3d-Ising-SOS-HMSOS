-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module
public import TiltedIsing.Impl.RG.DensityTransferNativeExternalGraphs
public import TiltedIsing.Impl.RG.DensityTransferRoutedNativeLines
public import TiltedIsing.Impl.RG.DensityMixedJoinRate
public import TiltedIsing.Impl.Reference.C3SeedModeShapes
public import TiltedIsing.Impl.Reference.ReceivingLabelledSeries
import all TiltedIsing.Impl.Reference.C3SeedModeShapes
import all TiltedIsing.Impl.Reference.C3AnnularLogPolarization
import all TiltedIsing.Impl.Reference.SelectedCenteredConnected
import all TiltedIsing.Impl.Reference.ReceivingParity
import all TiltedIsing.Impl.Reference.ReceivingInteraction
import all TiltedIsing.Impl.Reference.ReceivingSeries
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedResummation
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorModeContinuumRouting
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorModeLoopReindex
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorModeLineRouting
import TiltedIsing.Impl.Reference.ReceivingScalar
import TiltedIsing.Impl.Reference.NativeTransferRepresentation
import TiltedIsing.Impl.Reference.GMT17PureLocalGaussianBridge
import TiltedIsing.Impl.Reference.GMT17PureLocalCumulantNaturality
import TiltedIsing.Impl.RG.SharpTwoEdgeWardMarkedLogSeries
import TiltedIsing.Impl.RG.ReferenceUVFormalSourceRestriction
public import TiltedIsing.Impl.Reference.SelectedColumnVacuumLog
import TiltedIsing.Impl.Reference.PositionTorusTrack
import TiltedIsing.Impl.Reference.MarkedScalar
import TiltedIsing.Impl.Reference.PositionKineticContactDifference
import TiltedIsing.Impl.RG.DensityTransferJoins
import TiltedIsing.Impl.RG.DensityReferenceMixedColumns
import TiltedIsing.Impl.RG.SmoothSourceLocalizedTrees
import TiltedIsing.Impl.RG.CoefficientRgSourceShellSums
import Mathlib.Tactic

public section
namespace TiltedIsing.Impl.Reference.Packet7R1
open Classical TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock SiteCluster
open MvPowerSeries

/-- The formal connected response in the ordinary exponent variable. -/
@[expose] noncomputable def p8Two {m : ℕ} (C : Fin m → ℂ) (V X Y : Alg m) :=
  let M := markedStepLogSeries (partialWick C) V
  M (X * Y) - M X * M Y

private theorem p8Moment {m : ℕ} (C : Fin m → ℂ)
    (A : Option (Fin 2) → Grassmann.Algebra.even (2*m))
    (U : Option (Fin 2) → Alg m)
    (h : ∀ i, nativeReceivingTwoBlockEvenSplitReindexed m (A i) = splitAlg (U i))
    (r p q : ℕ) :
    let F := nativeReceivingTwoBlockEvenSplitReindexed m
    let E := packet7C3EvenExpectation (Matrix.diagonal C) F
      (nativeReceivingTwoBlockEvenSplitReindexed_even m)
    let Z := referenceUV_exponentialPartition E A
    let a := Finsupp.single none r + Finsupp.single (some (0 : Fin 2)) p + Finsupp.single (some 1) q
    phiEmbed (coeff a Z).val = partialWick C
      (((r.factorial : ℂ)⁻¹ • U none ^ r) *
       ((p.factorial : ℂ)⁻¹ • U (some 0) ^ p) *
       ((q.factorial : ℂ)⁻¹ • U (some 1) ^ q)) := by
  intro F E Z a
  let T i := ((a i).factorial : ℂ)⁻¹ • A i ^ a i
  have hz : (coeff a Z).val =
      externalCovarianceFunctional (Matrix.diagonal C) (F (∏ i, T i)) := rfl
  have hn : a none = r := by simp [a]
  have h0 : a (some 0) = p := by simp [a]
  have h1 : a (some 1) = q := by simp [a]
  rw [hz, Fintype.prod_option, Fin.prod_univ_two, partialWick_eq_external]
  simp only [T, F, hn, h0, h1, map_mul, map_smul, map_pow, h,
    LinearMap.comp_apply, AlgHom.toLinearMap_apply, mul_assoc]

private theorem p8Two_restrict {m : ℕ} (C : Fin m → ℂ)
    (A : Option (Fin 2) → Grassmann.Algebra.even (2*m))
    (U : Option (Fin 2) → Alg m)
    (h : ∀ i, nativeReceivingTwoBlockEvenSplitReindexed m (A i) = splitAlg (U i)) :
    let F := nativeReceivingTwoBlockEvenSplitReindexed m
    let E := packet7C3EvenExpectation (Matrix.diagonal C) F
      (nativeReceivingTwoBlockEvenSplitReindexed_even m)
    let Z := referenceUV_exponentialPartition E A
    let R := phiEmbed.comp (Grassmann.Algebra.even m).val
    let read (T : MvPowerSeries (Option (Fin 2)) (Grassmann.Algebra.even m)) :=
      PowerSeries.map R.toRingHom (referenceUV_couplingRestriction T)
    let D (i : Fin 2) (T : MvPowerSeries (Option (Fin 2)) (Grassmann.Algebra.even m)) :=
      pderiv (some i) T
    read (D 0 (D 1 (referenceUV_formalSourceLog Z))) =
      p8Two C (U none) (U (some 0)) (U (some 1)) := by
  intro F E Z R read D
  let S := referenceUV_formalSourceLog Z
  let M := firstSourceExternalMomentSeries (partialWick C) (U none)
  let K := markedStepLogSeries (partialWick C) (U none)
  have hZ : Z.constantCoeff = 1 := exponentialPartition_constant E (evenExpectation_one _ _ _) A
  have h0 : read Z = M := by
    ext r
    simp only [read, PowerSeries.coeff_map, referenceUV_coeff_couplingRestriction,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, M, firstSourceExternalMomentSeries,
      PowerSeries.coeff_mk]
    change phiEmbed (coeff _ Z).val = _
    simpa only [Finsupp.single_zero, add_zero, Nat.factorial_zero, Nat.cast_one, inv_one,
      pow_zero, one_smul, mul_one, map_smul] using p8Moment C A U h r 0 0
  have hunit : IsUnit M := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [M, firstSourceExternalMomentSeries, partialWick_one]
  have h1 (i : Fin 2) : read (D i S) = K (U (some i)) := by
    obtain ⟨z,hz⟩ := (isUnit_iff_constantCoeff.mpr (hZ ▸ isUnit_one) : IsUnit Z)
    have ha := referenceUV_sourceDerivative_killCompl_eq_logProduct
      (⟨fun _ : Unit => none, fun _ _ _ => Subsingleton.elim _ _⟩ : Unit ↪ Option (Fin 2))
      z (hz ▸ hZ) (some i)
    have hb : referenceUV_couplingRestriction (D i Z) =
        referenceUV_couplingRestriction Z * referenceUV_couplingRestriction (D i S) := by
      simpa only [hz, referenceUV_couplingRestriction, D, S] using ha
    have hc : read (D i Z) = M * read (D i S) :=
      (congrArg (PowerSeries.map R.toRingHom) hb).trans
        ((map_mul _ _ _).trans (congrArg (· * read (D i S)) h0))
    apply hunit.mul_left_cancel
    rw [← hc, show M * K (U (some i)) = _ from
      momentSeries_mul_markedStepLogSeries _ (partialWick_one C) _ _]
    ext r
    simp only [read, D, PowerSeries.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      markedStepMomentSeries, firstSourceExternalMomentSeries, PowerSeries.coeff_mk,
      LinearMap.comp_apply, LinearMap.mulRight_apply]
    change R (PowerSeries.coeff r (referenceUV_restrictedSourceDerivative i Z)) = _
    rw [referenceUV_coeff_restrictedSourceDerivative]
    change phiEmbed (coeff _ Z).val = _
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl
    · simpa only [Finsupp.single_zero, add_zero, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one,
        inv_one, pow_zero, pow_one, one_smul, mul_one, smul_mul_assoc, map_smul] using p8Moment C A U h r 1 0
    · simpa only [Finsupp.single_zero, add_zero, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one,
        inv_one, pow_zero, pow_one, one_smul, mul_one, smul_mul_assoc, map_smul] using p8Moment C A U h r 0 1
  have h12 : read (D 0 (D 1 Z)) =
      M * (read (D 0 (D 1 S)) + read (D 0 S) * read (D 1 S)) := by
    rw [← h0]
    simpa only [map_mul, map_add, referenceUV_restrictedSourceDerivative, S, D, read] using
      congrArg (PowerSeries.map R.toRingHom) (referenceUV_couplingRestriction_twoSourceProduct Z hZ 0 1)
  change read (D 0 (D 1 S)) = K (U (some 0) * U (some 1)) - K (U (some 0)) * K (U (some 1))
  apply eq_sub_of_add_eq
  apply hunit.mul_left_cancel
  rw [h1, h1] at h12
  rw [← h12, show M * K (U (some 0) * U (some 1)) = _ from
    momentSeries_mul_markedStepLogSeries _ (partialWick_one C) _ _]
  ext r
  simp only [read, D, PowerSeries.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    markedStepMomentSeries, firstSourceExternalMomentSeries, PowerSeries.coeff_mk,
    LinearMap.comp_apply, LinearMap.mulRight_apply]
  rw [referenceUV_coeff_restrictedTwoSourceDerivative Z (by decide : (0 : Fin 2) ≠ 1)]
  change phiEmbed (coeff _ Z).val = _
  simpa only [Nat.factorial_one, Nat.cast_one, inv_one, pow_one, one_smul, smul_mul_assoc,
    map_smul, mul_assoc] using p8Moment C A U h r 1 1

private theorem p8Mark {m : ℕ} (U : Option (Fin 2) → Alg m)
    (hu : ∀ i, parityMap _ (U i) = U i) :
    ∃ A : Option (Fin 2) → Grassmann.Algebra.even (2*m),
      ∀ i, nativeReceivingTwoBlockEvenSplitReindexed m (A i) = splitAlg (U i) := by
  let A : Option (Fin 2) → Grassmann.Algebra.even (2*m) := fun i =>
    ⟨(nativeReceivingTwoBlockSourceEquiv m).symm (U i), by
      apply (grassmannEven_iff_parityMap _).mpr
      change parityMap _ (ExteriorAlgebra.map
        (nativeReceivingTwoBlockGeneratorEquiv m).symm.toLinearMap (U i)) = _
      rw [parityMap_exteriorMap, hu]
      rfl⟩
  refine ⟨A, fun i => ?_⟩
  · change splitAlg (nativeReceivingTwoBlockSourceEquiv m
      ((nativeReceivingTwoBlockSourceEquiv m).symm (U i))) = _
    rw [AlgEquiv.apply_symm_apply]

private theorem p8Two_cast {m : ℕ} (C : Fin m → ℂ)
    (A : Option (Fin 2) → Grassmann.Algebra.even (2*m))
    (U : Option (Fin 2) → Alg m)
    (h : ∀ i, nativeReceivingTwoBlockEvenSplitReindexed m (A i) = splitAlg (U i)) (r : ℕ) :
    PowerSeries.coeff r (p8Two C (U none) (U (some 0)) (U (some 1))) =
      phiEmbed ((r.factorial : ℂ)⁻¹ • gaussianCovarianceJointCumulant (Matrix.diagonal C)
        (fun i : Fin (r+2) => splitAlg
          (Fin.addCases (fun _ : Fin r => U none) (fun k : Fin 2 => U (some k)) i))) := by
  let F := nativeReceivingTwoBlockEvenSplitReindexed m
  let Z := referenceUV_exponentialPartition
    (packet7C3EvenExpectation (Matrix.diagonal C) F (nativeReceivingTwoBlockEvenSplitReindexed_even m)) A
  rw [← p8Two_restrict C A U h]
  simp only [PowerSeries.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [referenceUV_coeff_restrictedTwoSourceDerivative (referenceUV_formalSourceLog Z)
    (by decide : (0 : Fin 2) ≠ 1)]
  change phiEmbed (coeff _ (referenceUV_formalSourceLog Z)).val = _
  rw [nativeReceivingTwoMarkLogCoeff_eq_cumulant_reindexed m r C A]
  have he : (fun i : Fin (r+2) => F
      (Fin.addCases (fun _ : Fin r => A none) (fun k : Fin 2 => A (some k)) i)) =
      fun i => splitAlg (Fin.addCases (fun _ : Fin r => U none) (fun k : Fin 2 => U (some k)) i) := by
    funext i
    refine Fin.addCases (m := r) (n := 2) (fun k => ?_) (fun k => ?_) i
    · simp only [Fin.addCases_left]
      exact h none
    · simp only [Fin.addCases_right]
      exact h (some k)
  rw [he]

/-- The two labelled response has ordinary factorial only. -/
theorem p8Two_coeff {m : ℕ} (C : Fin m → ℂ) (V X Y : Alg m)
    (hV : parityMap _ V = V) (hX : parityMap _ X = X) (hY : parityMap _ Y = Y) (r : ℕ) :
    PowerSeries.coeff r (p8Two C V X Y) =
      phiEmbed ((r.factorial : ℂ)⁻¹ • gaussianCovarianceJointCumulant (Matrix.diagonal C)
        (fun i : Fin (r+2) => splitAlg
          (Fin.addCases (fun _ : Fin r => V) (fun k : Fin 2 => if k = 0 then X else Y) i))) := by
  let U : Option (Fin 2) → Alg m := fun i => i.elim V (fun k => if k = 0 then X else Y)
  have hu (i) : parityMap _ (U i) = U i := by
    cases i with
    | none => exact hV
    | some k => by_cases hk : k = 0 <;> simp [U, hk, hX, hY]
  obtain ⟨A,h⟩ := p8Mark U hu
  exact p8Two_cast C A U h r

theorem p8Connected {r q : ℕ} (b w : Fin q → Fin (r+1)) (σ : Equiv.Perm (Fin q))
    (h : (diracWickContractionGraph b w σ).reachableSetoid = ⊤) :
    (diracWickContractionGraph b w σ).Connected := by
  refine ⟨fun i j => ?_⟩
  change (diracWickContractionGraph b w σ).reachableSetoid.r i j
  rw [h]
  trivial

/-- Each realized charge gets exactly one rooted loop sum. -/
@[expose] noncomputable def p8Route {r q : ℕ} (c L : ℝ)
    (b w : Fin q → Fin (r+1)) (σ : Equiv.Perm (Fin q))
    (h : (diracWickContractionGraph b w σ).reachableSetoid = ⊤)
    (W : (Fin q → Fin (irDim c L)) → ℂ) : ℂ :=
  let hc := p8Connected b w σ h
  let e := (exists_wickTreeLoopEquiv (A := ℤ × ℤ) b w σ 0 hc).choose
  let d (l : Fin q → Fin (irDim c L)) := wickLineDivergence b w σ (doubledModeMomentum c L ∘ l)
  ∑ a ∈ Finset.univ.image d, routedLineSum c L (wickTreeLoopRoute b w σ 0 hc e a) W

theorem p8Route_eq {r q : ℕ} (c L : ℝ)
    (b w : Fin q → Fin (r+1)) (σ : Equiv.Perm (Fin q))
    (h : (diracWickContractionGraph b w σ).reachableSetoid = ⊤)
    (W : (Fin q → Fin (irDim c L)) → ℂ) : p8Route c L b w σ h W = ∑ l, W l := by
  let hc := p8Connected b w σ h
  let t := exists_wickTreeLoopEquiv (A := ℤ × ℤ) b w σ 0 hc
  let e := t.choose
  have he := t.choose_spec.1
  let d (l : Fin q → Fin (irDim c L)) := wickLineDivergence b w σ (doubledModeMomentum c L ∘ l)
  let A := Finset.univ.image d
  trans ∑ a ∈ A, ∑ l, if d l = a then W l else 0
  · unfold p8Route
    refine Finset.sum_congr rfl fun a ha => ?_
    obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp ha
    let p := doubledModeMomentum c L ∘ l
    have hz : ∑ v, d l v = 0 := wickLineDivergence_sum b w σ p
    have hp (f : (ℤ × ℤ) →+ ℤ) (ho : ∀ i, Odd (f (p i))) (v : Fin (r+1)) :
        (f (d l v) : ZMod 2) = wickLineDivergence b w σ (fun _ => 1) v := by
      let g := (Int.castAddHom (ZMod 2)).comp f
      have hg : g ∘ p = fun _ => 1 := funext fun i => (ho i).intCast_zmod_two
      rw [← hg, wickLineDivergence_map]
      rfl
    have ho (i) : Odd (p i).1 ∧ Odd (p i).2 := by
      let x := ((irEquiv c L).symm (l i)).1.val
      exact ⟨⟨x.1,rfl⟩,⟨x.2,rfl⟩⟩
    symm
    trans ∑ u, @ite ℂ (d u = d l) (Classical.propDecidable _) (W u) 0
    · refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hx : d u = d l
      · rw [ite_eq_left hx, ite_eq_left hx]
      · rw [ite_eq_right hx, ite_eq_right hx]
    refine sum_conservingLines_eq_routedLineSum c L (fun j => e (.inr j))
      (fun u => wickLineDivergence b w σ u = d l)
      (wickTreeLoopRoute b w σ 0 hc e (d l)) ?_ ?_ W
    · intro m hm
      obtain ⟨h₁,h₂,_⟩ := wickTreeLoopRoute_spec b w σ 0 hc e he (d l) hz m
      exact ⟨h₁,h₂,fun i =>
        ⟨wickTreeLoopRoute_odd he (d l) hz m (AddMonoidHom.fst ℤ ℤ)
          (hp _ fun j => (ho j).1) (fun j => (hm j).1) i,
         wickTreeLoopRoute_odd he (d l) hz m (AddMonoidHom.snd ℤ ℤ)
          (hp _ fun j => (ho j).2) (fun j => (hm j).2) i⟩⟩
    · intro u hu _
      exact ((wickTreeLoopRoute_spec b w σ 0 hc e he (d l) hz
        (u ∘ fun j => e (.inr j))).2.2 u hu (fun _ => rfl)).symm
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_ite_eq, ite_eq_left (show d l ∈ A from Finset.mem_image_of_mem _ (Finset.mem_univ l))]

/-- Signed routed value of one shape, with all mode assignments in the line weight. -/
@[expose] noncomputable def p8Pair {r n : ℕ} {I : Type} [Fintype I]
    {colour : Fin n → Bool} (c L : ℝ) (C : Fin (irDim c L) → ℂ)
    (a : GaussianOccurrenceFamily (Fin (r+1)) n) (E : BalancedWickChoice colour)
    (u : I → Fin n → Fin (irDim c L)) (z : I → ℂ) : ℂ :=
  let role := firstTreeChoiceRole colour E.val
  let f := balancedWickFamily a E
  let B x := u x ∘ firstTreeRoleBlackSlot role E.property
  let W x := u x ∘ firstTreeRoleWhiteSlot role E.property
  ∑ σ : Equiv.Perm (Fin (firstTreeRoleCount role .fastBlack)),
    if h : (diracWickContractionGraph f.blackVertex f.whiteVertex σ).reachableSetoid = ⊤ then
      p8Route c L f.blackVertex f.whiteVertex σ h (fun l =>
        (∑ x, if W x = l ∧ ∀ i, B x (σ i) = W x i then z x else 0) *
          f.wickSign * ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, C (l i))
    else 0

theorem p8Pair_eq {r n : ℕ} {I : Type} [Fintype I] {colour : Fin n → Bool}
    (c L : ℝ) (C : Fin (irDim c L) → ℂ)
    (a : GaussianOccurrenceFamily (Fin (r+1)) n) (E : BalancedWickChoice colour)
    (u : I → Fin n → Fin (irDim c L)) (v : I → Fin n → GeneratorSpace (irDim c L))
    (z : I → ℂ) (R : Grassmann.Algebra (irDim c L) →ₗ[ℂ] ℂ) :
    let role := firstTreeChoiceRole colour E.val
    R (∑ x, z x • balancedWickGraphPolynomial (Matrix.diagonal C) a E (u x) (u x) (v x)) =
      p8Pair c L C a E u (fun x => z x * R (ExteriorAlgebra.ιMulti ℂ
        (firstTreeRoleCount role .external) (v x ∘ firstTreeRoleExternalSlot role E.property))) := by
  intro role
  rw [sum_weighted_balancedWickGraphPolynomial_diagonal_eq_pairingShapes, map_sum]
  unfold p8Pair
  refine Finset.sum_congr rfl fun σ _ => ?_
  let f := balancedWickFamily a E
  let B x := u x ∘ firstTreeRoleBlackSlot role E.property
  let W x := u x ∘ firstTreeRoleWhiteSlot role E.property
  by_cases h : (diracWickContractionGraph f.blackVertex f.whiteVertex σ).reachableSetoid = ⊤
  · rw [ite_eq_left h, dite_eq_left h, p8Route_eq, map_sum]
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun l x =>
      (if W x = l ∧ ∀ i, B x (σ i) = W x i then z x * R (ExteriorAlgebra.ιMulti ℂ
        (firstTreeRoleCount role .external) (v x ∘ firstTreeRoleExternalSlot role E.property)) else 0)
        * f.wickSign * ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, C (l i))]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single (W x)]
    · by_cases hx : ∀ i, B x (σ i) = W x i
      · rw [ite_eq_left hx, ite_eq_left ⟨rfl,hx⟩, map_smul, smul_eq_mul]
        ring
      · rw [ite_eq_right hx, ite_eq_right (fun h => hx h.2), map_zero, zero_mul, zero_mul, zero_mul]
    · intro y _ hy
      rw [ite_eq_right (fun h => hy h.1.symm), zero_mul, zero_mul, zero_mul]
    · simp
  · rw [ite_eq_right h, dite_eq_right h, map_zero]

/-- The vertices stay in the input order. The factorial counts ordinary vertices only. -/
@[expose] noncomputable def p8Graph {n : ℕ} (c L : ℝ) (C : Fin (irDim c L) → ℂ)
    (r : ℕ) (V : Fin (n+1) → Alg (irDim c L)) (R : Alg (irDim c L) →ₗ[ℂ] ℂ) : ℂ :=
  let m := irDim c L
  let T := R.comp (embedSplitModes m).toLinearMap
  (((n+1).factorial : ℂ) * (r.factorial : ℂ)⁻¹) *
    ∑ a : Fin (n+1) → Packet7C3SeedShape m,
      let d := ∑ i, (a i).1.val.val
      let f := orderedModeOccurrenceFamily (fun i => (a i).1.val.val)
      let o := (finSigmaFinEquiv (n := fun i => (a i).1.val.val)).symm
      let col (i : Fin d) := (a (o i).1).2 (o i).2
      let label (S : (i : Fin (n+1)) → Packet7C3SeedAssignments (a i)) (i : Fin d) :=
        packet7C3SeedLabel (a (o i).1) (S (o i).1) (o i).2
      ∑ E : BalancedWickChoice col,
        let role := firstTreeChoiceRole col E.val
        p8Pair c L C f E (fun S => genSite ∘ label S) (fun S =>
          (((n+1).factorial : ℂ)⁻¹ * ∏ i, (basis m).coord (S i).val.val (V i)) *
            T (ExteriorAlgebra.ιMulti ℂ (firstTreeRoleCount role .external)
              ((fun i => Pi.single (label S i) 1) ∘ firstTreeRoleExternalSlot role E.property)))

private theorem p8Cumulant {n m : ℕ} (C : Fin m → ℂ) (r : ℕ) (V : Fin (n+1) → Alg m) :
    phiEmbed ((r.factorial : ℂ)⁻¹ • gaussianCovarianceJointCumulant (Matrix.diagonal C)
      (fun i => splitAlg (substitute (V i)))) =
    (((n+1).factorial : ℂ) * (r.factorial : ℂ)⁻¹) • embedSplitModes m
      (siteMixedLogCoefficient (Matrix.diagonal C) (fun i => ExteriorAlgebra.map (splitModeGen m) (V i))) := by
  let Q := extSiteMap (identityModeProbe m) (identityModeProbe m)
  let W i := ExteriorAlgebra.map (splitModeGen m) (V i)
  have he : (fun i => splitAlg (substitute (V i))) = fun i =>
      ExteriorAlgebra.map ((LinearMap.id : GeneratorSpace m →ₗ[ℂ] GeneratorSpace m).prodMap Q)
        (SiteCluster.diagSub m (W i)) := by
    funext i
    rw [substitute_eq_splitMode]
    exact nativeReceivingSplit_substitutedSite m (W i)
  rw [he, gaussianCovarianceJointCumulant_map_external, siteMixedLogCoefficient,
    map_smul, map_smul, smul_smul]
  have hn : ((n+1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [mul_comm _ ((r.factorial : ℂ)⁻¹), mul_assoc, mul_inv_cancel₀ hn, mul_one]
  rfl

theorem p8Graph_eq {n : ℕ} (c L : ℝ) (C : Fin (irDim c L) → ℂ)
    (r : ℕ) (V : Fin (n+1) → Alg (irDim c L))
    (hV : ∀ i, parityMap _ (V i) = V i) (R : Alg (irDim c L) →ₗ[ℂ] ℂ) :
    R (phiEmbed ((r.factorial : ℂ)⁻¹ • gaussianCovarianceJointCumulant (Matrix.diagonal C)
      (fun i => splitAlg (substitute (V i))))) = p8Graph c L C r V R := by
  let m := irDim c L
  let T := R.comp (embedSplitModes m).toLinearMap
  have he (i) := packet7C3_splitMode_eq_sum_shapes_of_even (V i)
    (fun _ h => coord_eq_zero_of_parity_of_odd (Nat.not_even_iff_odd.mp h) (hV i))
  rw [p8Cumulant, map_smul, smul_eq_mul]
  simp_rw [he]
  rw [siteMixedLogCoefficient_diagonal_eq_shapeSum_of_orderedModes (r := n) C
    (A := fun _ => Packet7C3SeedShape m) (M := fun _ a => Packet7C3SeedAssignments a)
    (fun _ a => a.1.val.val) (fun _ a => a.2) (fun i _ S => (basis m).coord S.val.val (V i))
    (fun _ => packet7C3SeedLabel) (fun _ a => a.1.property) (fun _ => packet7C3SeedLabel_colour)]
  unfold p8Graph
  apply congrArg (fun z : ℂ => (((n+1).factorial : ℂ) * (r.factorial : ℂ)⁻¹) * z)
  rw [show ∀ U, R (embedSplitModes m U) = T U from fun _ => rfl, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  dsimp only
  rw [map_sum]
  refine Finset.sum_congr rfl fun E _ => ?_
  let d := ∑ i, (a i).1.val.val
  let o := (finSigmaFinEquiv (n := fun i => (a i).1.val.val)).symm
  let label (S : (i : Fin (n+1)) → Packet7C3SeedAssignments (a i)) (i : Fin d) :=
    packet7C3SeedLabel (a (o i).1) (S (o i).1) (o i).2
  exact p8Pair_eq c L C (orderedModeOccurrenceFamily (fun i => (a i).1.val.val)) E
    (fun S => genSite ∘ label S) (fun S i => Pi.single (label S i) 1)
    (fun S => ((n+1).factorial : ℂ)⁻¹ * ∏ i, (basis m).coord (S i).val.val (V i)) T

theorem p8Terminal {c L : ℝ} (C : Fin (irDim c L) → ℂ) (V X Y : Alg (irDim c L))
    (hV : parityMap _ V = V) (hX : parityMap _ X = X) (hY : parityMap _ Y = Y)
    (r : ℕ) (R : Alg (irDim c L) →ₗ[ℂ] ℂ) :
    R (PowerSeries.coeff r (p8Two C (substitute V) (substitute X) (substitute Y))) =
      p8Graph c L C r (n := r+1)
        (Fin.addCases (m := r) (n := 2) (fun _ : Fin r => V) (fun k : Fin 2 => if k = 0 then X else Y)) R := by
  have hp (A : Alg (irDim c L)) (hA : parityMap _ A = A) :
      parityMap _ (substitute A) = substitute A := (parityMap_exteriorMap _ A).trans
        (congrArg substitute hA)
  rw [p8Two_coeff _ _ _ _ (hp _ hV) (hp _ hX) (hp _ hY), ← p8Graph_eq]
  · have he : (fun i : Fin (r+2) => Fin.addCases (m := r) (n := 2) (fun _ : Fin r => substitute V)
        (fun k : Fin 2 => if k = 0 then substitute X else substitute Y) i) =
        fun i => substitute (Fin.addCases (m := r) (n := 2) (fun _ : Fin r => V)
          (fun k : Fin 2 => if k = 0 then X else Y) i) := by
      funext i
      refine Fin.addCases (m := r) (n := 2) (fun k => ?_) (fun k => ?_) i
      · simp
      · by_cases hk : k = 0 <;> simp [hk]
    have he' := fun i => congrFun he i
    simp_rw [he']
  · intro i
    refine Fin.addCases (m := r) (n := 2) (fun k => ?_) (fun k => ?_) i
    · simp [hV]
    · by_cases hk : k = 0 <;> simp [hX, hY, hk]

theorem p8Joint {c L : ℝ} (C : Fin (irDim c L) → ℂ) (V J : Alg (irDim c L))
    (hV : parityMap _ V = V) (hJ : parityMap _ J = J)
    (r : ℕ) (R : Alg (irDim c L) →ₗ[ℂ] ℂ) :
    R (PowerSeries.coeff r (markedStepLogSeries (partialWick C) (substitute V) (substitute J))) =
      p8Graph c L C r (Fin.lastCases J (fun _ : Fin r => V)) R := by
  have hp (A : Alg (irDim c L)) (hA : parityMap _ A = A) :
      parityMap _ (splitAlg (substitute A)) = splitAlg (substitute A) := by
    unfold splitAlg substitute
    rw [parityMap_exteriorMap, parityMap_exteriorMap, hA]
  rw [coeff_markedStepLogSeries_partialWick_eq_cumulant _ _ _ (hp _ hV) (hp _ hJ), ← p8Graph_eq]
  · have he : Fin.lastCases (splitAlg (substitute J)) (fun _ : Fin r => splitAlg (substitute V)) =
        (fun i => splitAlg (substitute (Fin.lastCases J (fun _ : Fin r => V) i))) := by
      funext i
      refine Fin.lastCases ?_ (fun k => ?_) i <;> simp
    rw [he]
  · intro i
    refine Fin.lastCases ?_ (fun k => ?_) i <;> simp [hV, hJ]

attribute [local instance] sourceFiniteDimensional sourceNormedRing sourceNormedAlgebra sourceCompleteSpace

theorem p8One_sum {m : ℕ} (C : Fin m → ℂ) (V J : Alg m)
    (hV : scalarPart V = 0) (hw : scalarPart (partialWick C (expTrunc V)) ≠ 0)
    (hs : Summable (fun k => ‖firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries (scalarPart ∘ₗ partialWick C) V) k‖)) :
    let F := partialWick C
    let K := markedStepLogSeries F V J
    Summable (fun r => ‖PowerSeries.coeff r K‖) ∧
    HasSum (fun r => PowerSeries.coeff r K)
      (normalizedWeightInsertion (F (expTrunc V)) (F (expTrunc V * J))) := by
  intro F K
  have hk := summable_norm_markedStepLogSeries_of_vacuumLog F (partialWick_one C) hV J hs
  have hp : F (expTrunc V) * (∑' r, PowerSeries.coeff r K) = F (expTrunc V * J) := by
    calc
      _ = (∑' r, PowerSeries.coeff r (firstSourceExternalMomentSeries F V)) *
          ∑' r, PowerSeries.coeff r K := by rw [momentSeries_tsum F hV]
      _ = ∑' r, PowerSeries.coeff r (firstSourceExternalMomentSeries F V * K) :=
        tsum_coeff_mul _ _ (momentSeries_summable F hV) hk
      _ = _ := by
        rw [show firstSourceExternalMomentSeries F V * K = markedStepMomentSeries F V J from
          momentSeries_mul_markedStepLogSeries F (partialWick_one C) V J,
          markedStepMomentSeries, momentSeries_tsum _ hV]
        rfl
  refine ⟨hk, ?_⟩
  rw [← hp, normalizedWeightInsertion, LinearMap.mulLeft_apply, ← mul_assoc,
    inverseWeight_mul hw, one_mul]
  exact hk.of_norm.hasSum

private theorem p8Series_mul {B : Type*} [NormedRing B] [CompleteSpace B]
    (P Q : PowerSeries B) {a b : B}
    (hP : Summable (fun n => ‖PowerSeries.coeff n P‖))
    (hQ : Summable (fun n => ‖PowerSeries.coeff n Q‖))
    (ha : HasSum (fun n => PowerSeries.coeff n P) a)
    (hb : HasSum (fun n => PowerSeries.coeff n Q) b) :
    HasSum (fun n => PowerSeries.coeff n (P * Q)) (a * b) := by
  have he : a * b = ∑' n, PowerSeries.coeff n (P * Q) :=
    (congrArg₂ (fun x y : B => x * y) ha.tsum_eq.symm hb.tsum_eq.symm).trans
      (tsum_coeff_mul P Q hP hQ)
  rw [he]
  exact (summable_norm_coeff_mul P Q hP hQ).of_norm.hasSum

private theorem p8Sum_read {m : ℕ} {P : ℕ → Alg m} {A : Alg m}
    (h : HasSum P A) (R : Alg m →ₗ[ℂ] ℂ) :
    HasSum (fun r => R (P r)) (R A) := by
  letI : IsTopologicalAddGroup (Alg m) :=
    SeminormedAddCommGroup.toIsTopologicalAddGroup
  let sourceBoundedSMul : IsBoundedSMul ℂ (Alg m) :=
    IsBoundedSMul.of_norm_smul_le (sourceNormedAlgebra m).norm_smul_le
  let sourceContinuousSMul : ContinuousSMul ℂ (Alg m) := IsBoundedSMul.continuousSMul
  exact h.map R R.continuous_of_finiteDimensional

/-- The native ordinary input before field addition. -/
@[expose] noncomputable def p8Exponent (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (j : ℕ) :=
  let c := packet7InitialRadius D
  let P := packet7C3Parameters D
  gmt20NativeShellInput P c L (nativeStepRatio D g j)
    (gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g j L)

private theorem p8Exponent_even (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (j : ℕ) :
    parityMap _ (p8Exponent D g L j) = p8Exponent D g L j := by
  simp only [p8Exponent, gmt20NativeShellInput, parityMap_rescaleEven, map_sub,
    parityMap_gmt20NativePotential, parityMap_localQuadratic]

theorem p8Joint_sum (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (j : ℕ)
    (Y J : Alg (irDim (packet7InitialRadius D) L)) (hj : parityMap _ J = J)
    (hv : nativeReceivingVacuum D g L j ≠ 0) :
    let c := packet7InitialRadius D
    let C := nativeReceivingCovariance D g L j
    let V := p8Exponent D g L j
    let U := rescaleEven (nativeDivisor D g j)⁻¹ J
    scalarPart (substitute V) = 0 →
    Summable (fun t => ‖firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries (scalarPart ∘ₗ partialWick C) (substitute V)) t‖) →
    ∀ R : Alg (irDim c L) →ₗ[ℂ] ℂ,
    HasSum (fun r => p8Graph c L C r (Fin.lastCases U (fun _ : Fin r => V)) R)
      (R (nativeReceivingMixed D g L j Y (0,J))) := by
  intro c C V U h0 hs R
  have h := p8Sum_read (p8One_sum C (substitute V) (substitute U) h0 hv hs).2 R
  have hu : parityMap _ U = U := (parityMap_rescaleEven _ J).trans (congrArg (rescaleEven (nativeDivisor D g j)⁻¹) hj)
  simp_rw [p8Joint C V U (p8Exponent_even D g L j) hu] at h
  simpa only [nativeReceivingMixed, mixedLogInsertionLinear, LinearMap.comp_apply,
    LinearMap.prodMap_apply, LinearMap.coprod_apply, LinearMap.mulLeft_apply,
    AlgHom.toLinearMap_apply, map_zero, zero_add, U, C, V, nativeReceivingWeight, p8Exponent] using h

private theorem p8Evolution {m : ℕ} (T : ℕ → Alg m →ₗ[ℂ] Alg m)
    (hT : ∀ j Z, parityMap _ Z = Z → parityMap _ (T j Z) = T j Z)
    (k j : ℕ) (X : Alg m) (hX : parityMap _ X = X) :
    parityMap _ (sourceRemainderEvolution T k j X) = sourceRemainderEvolution T k j X := by
  induction j with
  | zero => exact hX
  | succ j ih =>
    simp only [sourceRemainderEvolution]
    split_ifs
    · exact hT j _ ih
    · exact hX

private theorem p8Parity (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (j : ℕ)
    (X Y : Alg (irDim (packet7InitialRadius D) L))
    (hx : parityMap _ X = X) (hy : parityMap _ Y = Y) :
    parityMap _ (nativeReceivingMixed D g L j Y (X,0)) = nativeReceivingMixed D g L j Y (X,0) := by
  have hw : parityMap _ (nativeReceivingWeight D g L j) = nativeReceivingWeight D g L j :=
    parityMap_expTrunc (parityMap_nativeShellExponent _ _ _ _
      (parityMap_gmt20NativePotential _ _ _ _ _ _ _))
  simp only [nativeReceivingMixed, mixedLogInsertionLinear, LinearMap.comp_apply,
    LinearMap.prodMap_apply, LinearMap.coprod_apply, LinearMap.sub_apply, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply, AlgHom.toLinearMap_apply, map_zero, add_zero, normalizedWeightInsertion,
    inverseWeight, map_sum, map_sub, map_pow, map_one, map_mul, map_smul, parityMap_partialWick, hw,
    substitute, parityMap_exteriorMap, parityMap_rescaleEven, hx, hy]

/-- Center at the output before evaluating an earlier one-mark step. -/
theorem p8Transfer_sum (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (j : ℕ)
    (J : Alg (irDim (packet7InitialRadius D) L)) (hj : parityMap _ J = J)
    (hv : nativeReceivingVacuum D g L j ≠ 0) :
    let c := packet7InitialRadius D
    let C := nativeReceivingCovariance D g L j
    let V := p8Exponent D g L j
    let U := rescaleEven (nativeDivisor D g j)⁻¹ J
    let center : Alg (irDim c L) →ₗ[ℂ] Alg (irDim c L) :=
      LinearMap.id - (Algebra.linearMap ℂ _).comp scalarPart
    scalarPart (substitute V) = 0 →
    Summable (fun t => ‖firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries (scalarPart ∘ₗ partialWick C) (substitute V)) t‖) →
    ∀ R : Alg (irDim c L) →ₗ[ℂ] ℂ,
    HasSum (fun r => p8Graph c L C r (Fin.lastCases U (fun _ : Fin r => V)) (R.comp center))
      (R (nativeReceivingTransfer D g L j J)) := by
  intro c C V U center h0 hs R
  have he : center (nativeReceivingMixed D g L j 0 (0,J)) = nativeReceivingTransfer D g L j J :=
    congrArg Prod.snd (nativeReceivingPairStep_joint D g L j 0 J)
  rw [← he]
  exact p8Joint_sum D g L j 0 J hj hv h0 hs (R.comp center)

open Filter Metric TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- The three analytic guards of the history expansion hold together on the selected disc. -/
theorem p8Guards (support : ℝ) (hsupport : 0 < support)
    (hPrinted : GMT17Printed.GMT17Proposition10Input) :
    ∃ S > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      let D := packet7C3SelectedChart P
      ∃ d > 0, ∀ i (j : ℕ), ∀ᶠ L : ℝ in atTop, ∀ g ∈ ball (0 : ℂ) d,
        let C := nativeReceivingCovariance (D i) g L j
        let V := substitute (p8Exponent (D i) g L j)
        nativeReceivingVacuum (D i) g L j ≠ 0 ∧ scalarPart V = 0 ∧
        Summable (fun t => ‖firstSourceOrdinaryLogCoefficient
          (firstSourceExternalMomentSeries (scalarPart ∘ₗ partialWick C) V) t‖) := by
  obtain ⟨S,hS,hOrdinary⟩ :=
    selectedNativeOrdinaryUniformReceivingRows_of_proposition10 support hsupport hPrinted
  refine ⟨S,hS,?_⟩
  intro W b s P hs D
  obtain ⟨θ, Γ, δ, hθ, _, hδ, hLog⟩ :=
    selectedNativeColumnVacuumLog_of_uniformReceivingRows P
  obtain ⟨r, κ, ρ, e, hr, hκ, _, _, hρ, _, he, H⟩ := hOrdinary P hs θ Γ 1 hθ one_pos
  let d := min r δ
  refine ⟨d,lt_min hr hδ,?_⟩
  intro i j
  obtain ⟨hz₀,hv₀,u,hu⟩ := H i
  have sub : ball (0 : ℂ) d ⊆ ball 0 r := ball_subset_ball (min_le_left _ _)
  have hz (g : ℂ) (hg : g ∈ ball (0 : ℂ) d) := hz₀ g (sub hg)
  have hv (k : ℕ) := (hv₀ k).mono fun L hL g hg => hL g (sub hg)
  have hU : SelectedOrdinaryUniformReceivingRows (D i) d κ ρ e u :=
    fun k => (hu k).mono fun L hL g hg => hL g (sub hg)
  have h := hLog i d κ ρ e (min_le_right _ _) hκ.le hρ he u hU hz hv
  filter_upwards [h j, hv j] with L hL hvL g hg
  obtain ⟨hUV, hIR, hVac⟩ := hL g hg
  refine ⟨hvL g hg, scalarPart_nativeReceivingExponent_eq_zero_of_vacua (D i) g L j hUV hIR, ?_⟩
  simpa only [p8Exponent, nativePositionTorusTrackTarget, ite_true, zero_add,
    vacuumLogCoefficient_eq_cumulant, stepLogCoefficient_eq_cumulant,
    scalarPart_phiEmbed, map_smul, smul_eq_mul] using hVac

/-- The connected two-mark coefficient series sums to the normalized mixed readout
under the selected vacuum-log summability guards. -/
theorem p8Two_sum_of_vacuumLog {m : ℕ} (C : Fin m → ℂ) (V X Y : Alg m)
    (hV : scalarPart V = 0) (hw : scalarPart (partialWick C (expTrunc V)) ≠ 0)
    (hs : Summable (fun k => ‖firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries (scalarPart ∘ₗ partialWick C) V) k‖)) :
    HasSum (fun r => PowerSeries.coeff r (p8Two C V X Y))
      (mixedLogInsertionLinear (partialWick C) (expTrunc V) Y (X, 0)) := by
  let K := markedStepLogSeries (partialWick C) V
  have h (A) := p8One_sum C V A hV hw hs
  have hm := p8Series_mul (K X) (K Y) (h X).1 (h Y).1 (h X).2 (h Y).2
  simp only [p8Two, map_sub, mixedLogInsertionLinear, LinearMap.coprod_apply, map_zero, add_zero]
  letI : IsTopologicalAddGroup (Alg m) := SeminormedAddCommGroup.toIsTopologicalAddGroup
  exact (h (X*Y)).2.sub hm

/-- The terminal history row is the routed receiving graph sum whenever
the native vacuum and its ordinary log series satisfy their guards. -/
theorem p8Terminal_sum_of_vacuumLog (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (j : ℕ)
    (X Y : Alg (irDim (packet7InitialRadius D) L))
    (hx : parityMap _ X = X) (hy : parityMap _ Y = Y)
    (hv : nativeReceivingVacuum D g L j ≠ 0) :
    let c := packet7InitialRadius D
    let C := nativeReceivingCovariance D g L j
    let V := p8Exponent D g L j
    let P := rescaleEven (m := irDim c L) (nativeDivisor D g j)⁻¹
    scalarPart (substitute V) = 0 →
    Summable (fun t => ‖firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries (scalarPart ∘ₗ partialWick C) (substitute V)) t‖) →
    ∀ R : Alg (irDim c L) →ₗ[ℂ] ℂ,
    HasSum (fun r => p8Graph c L C r (n := r+1)
      (Fin.addCases (m := r) (n := 2) (fun _ => V)
        (fun k => if k = 0 then P X else P Y)) R)
      (R (nativeReceivingMixed D g L j Y (X,0))) := by
  intro c C V P h0 hs R
  have h := p8Sum_read (p8Two_sum_of_vacuumLog C (substitute V) (substitute (P X))
    (substitute (P Y)) h0 hv hs) R
  have hp (Z : Alg (irDim c L)) (hz : parityMap _ Z = Z) : parityMap _ (P Z) = P Z :=
    (parityMap_rescaleEven _ Z).trans (congrArg P hz)
  simp_rw [p8Terminal C V (P X) (P Y) (p8Exponent_even D g L j) (hp X hx) (hp Y hy)] at h
  simpa only [nativeReceivingMixed, LinearMap.comp_apply, LinearMap.prodMap_apply,
    AlgHom.toLinearMap_apply, map_zero, P, C, V, nativeReceivingWeight, p8Exponent] using h

/-- The terminal, seed, and join rows are all routed receiving graph sums
under the same vacuum-log summability guards. -/
theorem p8Rows_of_vacuumLog (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (L : ℝ) (k j : ℕ)
    (Y : ℕ → Alg (irDim (packet7InitialRadius D) L))
    (X H : Alg (irDim (packet7InitialRadius D) L))
    (hx : parityMap _ X = X) (hh : parityMap _ H = H) (hy : ∀ t, parityMap _ (Y t) = Y t)
    (hv : nativeReceivingVacuum D g L j ≠ 0) :
    let c := packet7InitialRadius D
    let C := nativeReceivingCovariance D g L j
    let V := p8Exponent D g L j
    let P := rescaleEven (m := irDim c L) (nativeDivisor D g j)⁻¹
    let R := trimSourceTransfer (fun t => nativeReceivingPairStep D g L t (Y t))
      (fun t => (nativeOutgoingProbe D g w L t).comp (LinearMap.fst ℂ _ _))
      (fun t => (nativeSourceUnit D g w L t, 0))
    let x t := sourceRemainderEvolution (nativeReceivingRemainder D g w L) k t X
    let T b := sourceRemainderEvolution (nativeReceivingTransfer D g L) b j
    let J t := T (t+1) (R t (x t, 0)).2
    let emit := scalarPart.comp (nativeReceivingMixed D g L j (Y j))
    let joint (Z : Alg (irDim c L)) (r : ℕ) :=
      p8Graph c L C r (Fin.lastCases (P Z) (fun _ : Fin r => V)) scalarPart
    scalarPart (substitute V) = 0 →
    Summable (fun t => ‖firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries (scalarPart ∘ₗ partialWick C) (substitute V)) t‖) →
    HasSum (fun r => p8Graph c L C r (n := r+1)
      (Fin.addCases (m := r) (n := 2) (fun _ => V)
        (fun s => if s = 0 then P (x j) else P (Y j))) scalarPart) (emit (x j,0)) ∧
    HasSum (joint (T k H)) (emit (0,T k H)) ∧
    ∀ t ∈ Finset.Ico k j, HasSum (joint (J t)) (emit (0,J t)) := by
  intro c C V P R x T J emit joint h0 hs
  have he (t) : parityMap _ (x t) = x t :=
    p8Evolution (nativeReceivingRemainder D g w L)
      (fun i _ h => parityMap_nativeReceivingRemainder D g w L i h) k t X hx
  have ht (b) (Z : Alg (irDim c L)) (hz : parityMap _ Z = Z) :
      parityMap _ (T b Z) = T b Z :=
    p8Evolution (nativeReceivingTransfer D g L)
      (fun i _ h => parityMap_nativeReceivingTransfer D g L i h) b j Z hz
  refine ⟨p8Terminal_sum_of_vacuumLog D g L j _ _ (he j) (hy j) hv h0 hs scalarPart,
    p8Joint_sum D g L j _ _ (ht k H hh) hv h0 hs scalarPart, fun t _ => ?_⟩
  have hm := p8Parity D g L t (x t) (Y t) (he t) (hy t)
  have hj : parityMap _ (J t) = J t := by
    apply ht
    simp [R, trimSourceTransfer, nativeReceivingPairStep]
    exact hm
  exact p8Joint_sum D g L j _ _ hj hv h0 hs scalarPart

end TiltedIsing.Impl.Reference.Packet7R1
end

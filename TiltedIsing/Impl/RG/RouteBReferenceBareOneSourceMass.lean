-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3CompactStatement
import TiltedIsing.Impl.RG.FirstTreesOccurrenceRelabelling
import TiltedIsing.Impl.RG.ReferenceUVTorusBareSourceEndpoint
import TiltedIsing.Impl.Reference.GMT17PureLocalGaussianBridge
import Mathlib.Tactic

/-! # Signed mass of the bare one-source density -/

public section

open MeasureTheory Set
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann TiltedIsing.Impl.Reference

private theorem bareSource_slotCard :
    Fintype.card (ReferenceUVBareSlot 0 1) = 2 := by
  simp [ReferenceUVBareSlot, Fintype.card_sigma, referenceUV_bareDegree]

private theorem bareSource_selection_univ
    (s : {s // s ∈ referenceUV_bareSelections 0 1 2}) :
    s.val = Finset.univ := by
  classical
  have hs := (Finset.mem_filter.mp s.property).2.2
  have hcard (t : Finset (ReferenceUVBareSlot 0 1)) :
      firstTreeRoleCount (referenceUV_bareRole t) .external = t.card := by
    rw [firstTreeRoleCount, ← Fintype.card_coe t]
    apply Fintype.card_congr (Equiv.subtypeEquivRight _)
    intro j
    change referenceUV_bareRole t j = .external ↔ j ∈ t
    unfold referenceUV_bareRole
    split_ifs <;> simp_all
  exact Finset.eq_univ_of_card s.val ((hcard s.val).symm.trans (hs.trans bareSource_slotCard.symm))

private theorem bareSource_univ_selection :
    (Finset.univ : Finset (ReferenceUVBareSlot 0 1)) ∈ referenceUV_bareSelections 0 1 2 := by
  classical
  unfold referenceUV_bareSelections
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  simp [referenceUV_bareRole, firstTreeRoleCount, referenceUV_bareDegree]

private theorem bareSource_cumulant_allExternal
    {n d : ℕ} (C : Matrix (Fin n) (Fin n) ℂ) (x y : GeneratorSpace d) :
    gaussianCovarianceJointCumulant C (fun _ : Fin 1 =>
      ExteriorAlgebra.ι ℂ (0, x) * ExteriorAlgebra.ι ℂ (0, y)) =
      ExteriorAlgebra.ι ℂ x * ExteriorAlgebra.ι ℂ y := by
  rw [gaussianCovarianceJointCumulant, gaussianJointCumulant_singleton,
    externalCovarianceFunctional_doubled]
  let I := ExteriorAlgebra.map (LinearMap.inr ℂ (GeneratorSpace n) (GeneratorSpace d))
  have h :
      ExteriorAlgebra.ι ℂ ((0, x) : GeneratorSpace n × GeneratorSpace d) *
        ExteriorAlgebra.ι ℂ ((0, y) : GeneratorSpace n × GeneratorSpace d) =
        I (ExteriorAlgebra.ι ℂ x * ExteriorAlgebra.ι ℂ y) := by
    simp [I, ExteriorAlgebra.map_apply_ι]
  rw [h, ← one_mul (I _)]
  conv_lhs => arg 2; arg 1; rw [← map_one (ExteriorAlgebra.map
    (LinearMap.inl ℂ (GeneratorSpace n) (GeneratorSpace d)))]
  rw [externalCovarianceFunctional_separated]
  rw [TiltedIsing.Impl.Reference.TwoBlock.gaussianCovarianceFunctional_one', one_smul]

private theorem bareSource_insertion_order
    (L : ℝ) (v : ReferenceUVSquareTorus L → ℂ) (χ : Fin 1 → Bool)
    (s : {s // s ∈ referenceUV_bareSelections 0 1 2}) (j : Fin 2 ⊕ Fin 1)
    (x : ReferenceUVBarePositions 0 1)
    (b w : Fin 2)
    (hb : (referenceUV_bareRetainedWord χ s b).2 = true)
    (hw : (referenceUV_bareRetainedWord χ s w).2 = false) :
    let A := referenceUV_bareSelectedCoefficient L v χ s j
    A.occurrences.insertion (gaussianPhysicalSourceVectors id id (A.retainedProbes x)) 0 =
      ExteriorAlgebra.ι ℂ ((0, blackVector b) : GeneratorSpace A.contractedPairs × GeneratorSpace 2) *
        ExteriorAlgebra.ι ℂ ((0, blackVector w) : GeneratorSpace A.contractedPairs × GeneratorSpace 2) := by
  classical
  intro A
  let d := referenceUV_bareDegree 0 1
  let R := referenceUV_bareRole s.val
  let h := (Finset.mem_filter.mp s.property).2
  let k := firstTreeRoleCount R .fastBlack
  let E := firstTreeBalancedRoleEnum R h.1
  let U := gaussianPhysicalSourceVectors (m := k) (q := k) id id (A.retainedProbes x)
  let Q := jetKernelOneStepInputEnum d
  have hU (i : Fin 2) : U (E.symm (Q (referenceUV_bareRetainedSlot s i))) =
      (0, blackVector i) := by
    have hIdx : Q (referenceUV_bareRetainedSlot s i) =
      E (Fin.natAdd (k+k) (Fin.cast h.2.symm i)) := by
      unfold referenceUV_bareRetainedSlot
      exact Q.apply_symm_apply _
    rw [hIdx, E.symm_apply_apply]
    change gaussianPhysicalSourceVectors id id
      (fun r => blackVector (Fin.cast h.2 r)) (Fin.natAdd (k+k) (Fin.cast h.2.symm i)) = _
    simp [gaussianPhysicalSourceVectors]
  have hb' : referenceUV_bareRetainedSlot s b = ⟨0,⟨0, by decide⟩⟩ := by
    have h0 : (referenceUV_bareRetainedSlot s b).2.val % 2 = 0 :=
      of_decide_eq_true hb
    have hp : (referenceUV_bareRetainedSlot s b).2.val < 2 :=
      (referenceUV_bareRetainedSlot s b).2.isLt
    rcases hS : referenceUV_bareRetainedSlot s b with ⟨u,i⟩
    have hu : u = 0 := Fin.ext (by have hu := u.isLt; omega)
    subst u
    rw [hS] at h0 hp
    change i.val < 2 at hp
    change i.val % 2 = 0 at h0
    exact congrArg (fun t : Fin (referenceUV_bareDegree 0 1 0) => (⟨0,t⟩ : JetKernelOneStepInputSlots
      (referenceUV_bareDegree 0 1))) (Fin.ext (by change i.val = 0; omega))
  have hw' : referenceUV_bareRetainedSlot s w = ⟨0,⟨1, by decide⟩⟩ := by
    have h0 : (referenceUV_bareRetainedSlot s w).2.val % 2 ≠ 0 :=
      of_decide_eq_false hw
    have hp : (referenceUV_bareRetainedSlot s w).2.val < 2 :=
      (referenceUV_bareRetainedSlot s w).2.isLt
    rcases hS : referenceUV_bareRetainedSlot s w with ⟨u,i⟩
    have hu : u = 0 := Fin.ext (by have hu := u.isLt; omega)
    subst u
    rw [hS] at h0 hp
    change i.val < 2 at hp
    change i.val % 2 ≠ 0 at h0
    exact congrArg (fun t : Fin (referenceUV_bareDegree 0 1 0) => (⟨0,t⟩ : JetKernelOneStepInputSlots
      (referenceUV_bareDegree 0 1))) (Fin.ext (by change i.val = 1; omega))
  change (firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily d) E).insertion U 0 = _
  simp only [GaussianOccurrenceFamily.insertion, firstTreeOccurrenceRelabel, jetKernelOneStepInputFamily,
    jetKernelOneStepInputWords, List.map_ofFn]
  change (List.ofFn (fun i : Fin 2 => ExteriorAlgebra.ι ℂ (U (E.symm (Q ⟨0, i⟩))))).prod = _
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
  change ExteriorAlgebra.ι ℂ (U (E.symm (Q ⟨0,⟨0, by decide⟩⟩))) *
    ExteriorAlgebra.ι ℂ (U (E.symm (Q ⟨0,⟨1, by decide⟩⟩))) = _
  rw [← hb', ← hw', hU b, hU w]
  rfl

private theorem bareSource_pair_coord (b w : Fin 2) (h : b ≠ w) :
    (monomialBasis 2).coord {0,1}
        (ExteriorAlgebra.ι ℂ (blackVector b) * ExteriorAlgebra.ι ℂ (blackVector w)) =
      if b = 0 then 1 else -1 := by
  have hpair : ExteriorAlgebra.ι ℂ (blackVector (0 : Fin 2)) *
      ExteriorAlgebra.ι ℂ (blackVector (1 : Fin 2)) = monomialBasis 2 {0,1} := by
    exact (TiltedIsing.Impl.Reference.TwoBlock.basis_pair (m := 1) (i := 0) (j := 1)
      (by decide)).symm
  fin_cases b <;> fin_cases w
  · exact (h rfl).elim
  · change (monomialBasis 2).coord {0,1}
      (ExteriorAlgebra.ι ℂ (blackVector (0 : Fin 2)) *
        ExteriorAlgebra.ι ℂ (blackVector (1 : Fin 2))) = 1
    rw [hpair]
    simp
  · change (monomialBasis 2).coord {0,1}
      (ExteriorAlgebra.ι ℂ (blackVector (1 : Fin 2)) *
        ExteriorAlgebra.ι ℂ (blackVector (0 : Fin 2))) = -1
    rw [generator_anticommute, hpair]
    simp
  · exact (h rfl).elim

private theorem bareSource_selected_density
    (L : ℝ) (v : ReferenceUVSquareTorus L → ℂ) (χ : Fin 1 → Bool)
    (s : {s // s ∈ referenceUV_bareSelections 0 1 2}) (j : Fin 2 ⊕ Fin 1)
    (x : ReferenceUVBarePositions 0 1)
    (b w : Fin 2)
    (hb : (referenceUV_bareRetainedWord χ s b).2 = true)
    (hw : (referenceUV_bareRetainedWord χ s w).2 = false)
    (C : Matrix (Fin (referenceUV_bareSelectedCoefficient L v χ s j).contractedPairs)
      (Fin (referenceUV_bareSelectedCoefficient L v χ s j).contractedPairs) ℂ) :
    let A := referenceUV_bareSelectedCoefficient L v χ s j
    (monomialBasis A.probeSize).coord A.monomial
      (gaussianCovarianceJointCumulant C
        (A.occurrences.insertion (gaussianPhysicalSourceVectors id id (A.retainedProbes x)))) =
      if b = 0 then 1 else -1 := by
  intro A
  have hI := bareSource_insertion_order L v χ s j x b w hb hw
  have hBW : b ≠ w := by
    intro he
    rw [he, hw] at hb
    exact Bool.noConfusion hb
  have hC (i : Fin 1) :
      A.occurrences.insertion (gaussianPhysicalSourceVectors id id (A.retainedProbes x)) i =
        ExteriorAlgebra.ι ℂ ((0, blackVector b) : GeneratorSpace A.contractedPairs × GeneratorSpace 2) *
          ExteriorAlgebra.ι ℂ ((0, blackVector w) : GeneratorSpace A.contractedPairs × GeneratorSpace 2) := by
    rw [Fin.eq_zero i]
    exact hI
  rw [funext hC]
  change (monomialBasis 2).coord (Finset.univ.image fun i : Fin 2 => i.castLE (by decide))
    (gaussianCovarianceJointCumulant (d := 2) C (fun _ : Fin 1 =>
      ExteriorAlgebra.ι ℂ (0, blackVector b) * ExteriorAlgebra.ι ℂ (0, blackVector w))) = _
  rw [bareSource_cumulant_allExternal]
  rw [show (Finset.univ.image fun i : Fin 2 => i.castLE (by decide) : Finset (Fin 4)) =
    {0,1} from by decide]
  exact bareSource_pair_coord b w hBW

private theorem bareSource_pinnedMeasure (L : ℝ)
    (v : ReferenceUVSquareTorus L → ℂ) (anchor : Fin (2*0+1)) :
    referenceUV_barePinnedMeasure (r := 0) (q := 1) L v anchor = VectorMeasure.dirac 0 1 := by
  classical
  have hanchor (i : Fin (2*0+1)) : i = anchor := Fin.ext (by have hi := i.isLt; have ha := anchor.isLt; omega)
  have hμ : (Measure.pi (fun _ : Fin (2*0+1) => Measure.dirac (0 : ℝ × ℝ))) =
      Measure.dirac (0 : ReferenceUVBarePositions 0 1) := by
    apply Measure.pi_eq
    intro s hs
    have hloc : (0 : ReferenceUVBarePositions 0 1) ∈ pi univ s ↔ 0 ∈ s anchor := by
      simp only [mem_pi, mem_univ, true_implies, Pi.zero_apply]
      exact ⟨fun h => h anchor, fun h i => hanchor i ▸ h⟩
    rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
    have hprod : (∏ i, (Measure.dirac (0 : ℝ × ℝ)) (s i)) =
        (Measure.dirac (0 : ℝ × ℝ)) (s anchor) := by
      rw [Fintype.prod_eq_single anchor]
      intro i hi
      exact (hi (hanchor i)).elim
    rw [hprod, Measure.dirac_apply' _ (hs anchor)]
    simp only [Set.indicator_apply, Pi.one_apply, hloc]
  simp only [referenceUV_barePinnedMeasure, hanchor, ite_true, Fintype.prod_empty, hμ]
  ext1 S hS
  rw [withDensityᵥ_apply (integrable_const 1) hS, integral_const, measureReal_def,
    Measure.restrict_apply MeasurableSet.univ, univ_inter,
    Measure.dirac_apply' 0 hS, Set.indicator_apply]
  by_cases h : (0 : ReferenceUVBarePositions 0 1) ∈ S <;> simp [h, hS]

private theorem bareSource_retained_chirality
    (χ : Fin 1 → Bool) (s : {s // s ∈ referenceUV_bareSelections 0 1 2}) (i : Fin 2) :
    (referenceUV_bareRetainedWord χ s i).1 = χ 0 := by
  change referenceUV_bareChirality χ (referenceUV_bareRetainedSlot s i) = _
  unfold referenceUV_bareChirality
  rw [dite_eq_right (Nat.not_lt_zero _)]
  congr 1
  exact Fin.eq_zero _

private theorem bareSource_ordered_mass
    (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ)
    (t : NativeUVC3TopDilation) (h : ℤ) (M : ℕ)
    (χ : Fin 1 → Bool) (α : Fin 2 → Bool × Bool) (j : Fin 2 ⊕ Fin 1)
    (b w : Fin 2)
    (hb : (referenceUV_bareRetainedWord χ ⟨Finset.univ, bareSource_univ_selection⟩ b).2 = true)
    (hw : (referenceUV_bareRetainedWord χ ⟨Finset.univ, bareSource_univ_selection⟩ w).2 = false) :
    nativeUVC3TopOrderedCoefficient (r := 0) L hL v t h M χ α j Set.univ =
      if referenceUV_bareRetainedWord χ ⟨Finset.univ, bareSource_univ_selection⟩ = α then
        if b = 0 then 1 else -1
      else 0 := by
  classical
  let s : {s // s ∈ referenceUV_bareSelections 0 1 2} := ⟨Finset.univ, bareSource_univ_selection⟩
  let : Unique {s // s ∈ referenceUV_bareSelections 0 1 2} :=
    ⟨⟨s⟩, fun u => Subtype.ext (bareSource_selection_univ u)⟩
  unfold nativeUVC3TopOrderedCoefficient
  rw [Finset.sum_filter, Fintype.sum_unique,
    show (default : {s // s ∈ referenceUV_bareSelections 0 1 2}) = s from rfl]
  change ((((↑(Nat.factorial 0) : ℂ) * ↑(Nat.factorial 1))⁻¹) •
    (if referenceUV_bareRetainedWord χ s = α then _ else 0 : VectorMeasure _ ℂ)) Set.univ = _
  norm_num only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, mul_one, inv_one, one_smul]
  change _ = if referenceUV_bareRetainedWord χ s = α then (if b = 0 then 1 else -1) else 0
  by_cases hα : referenceUV_bareRetainedWord χ s = α
  · simp only [ite_eq_left hα]
    let A := referenceUV_bareSelectedCoefficient L v χ s j
    let F x := (monomialBasis A.probeSize).coord A.monomial
      (gaussianCovarianceJointCumulant
        (nativeUVC3TopOccurrenceCovariance L hL t h M A.blackChirality A.whiteChirality
          (A.blackPosition x) (A.whitePosition x))
        (A.occurrences.insertion (gaussianPhysicalSourceVectors id id (A.retainedProbes x))))
    let z : ℂ := if b = 0 then 1 else -1
    have hF : F = fun _ => z := funext fun x =>
      bareSource_selected_density L v χ s j x b w hb hw _
    have hP : referenceUV_reanchor j ∘ A.positions = fun _ => 0 := by
      funext x i
      change x (referenceUV_bareOutputSites s i) - x (referenceUV_bareOutputSites s j) = 0
      rw [show referenceUV_bareOutputSites s i = referenceUV_bareOutputSites s j from
        (Fin.eq_zero _).trans (Fin.eq_zero _).symm, sub_self]
    have hM : A.measure = VectorMeasure.dirac 0 1 :=
      bareSource_pinnedMeasure L v _
    change ((A.measure.withDensity F (ContinuousLinearMap.mul ℝ ℂ)).map
      (referenceUV_reanchor j ∘ A.positions)) Set.univ = z
    rw [hP, VectorMeasure.map_apply _ measurable_const MeasurableSet.univ, preimage_univ,
      hF, hM, VectorMeasure.withDensity_apply_univ, VectorMeasure.integral_const]
    change z * (VectorMeasure.dirac (0 : ReferenceUVBarePositions 0 1) 1) Set.univ = z
    simp
  · simp [hα]

private theorem bareSource_retainedSlot_injective
    (s : {s // s ∈ referenceUV_bareSelections 0 1 2}) :
    Function.Injective (referenceUV_bareRetainedSlot s) := by
  intro i j hij
  unfold referenceUV_bareRetainedSlot at hij
  dsimp only at hij
  apply Fin.ext
  have he := (jetKernelOneStepInputEnum (referenceUV_bareDegree 0 1)).symm.injective hij
  have hv := congrArg Fin.val ((firstTreeBalancedRoleEnum _ _).injective he)
  simp only [Fin.val_natAdd, Fin.val_cast] at hv
  omega

private theorem bareSource_retainedWord_pair_cases
    (χ : Fin 1 → Bool) (s : {s // s ∈ referenceUV_bareSelections 0 1 2}) :
    referenceUV_bareRetainedWord χ s = ![(χ 0, true), (χ 0, false)] ∨
      referenceUV_bareRetainedWord χ s = ![(χ 0, false), (χ 0, true)] := by
  let r (i : Fin 2) := referenceUV_bareRetainedSlot s i
  have hf (i : Fin 2) : (r i).1 = 0 := Fin.ext (by have hi := (r i).1.isLt; omega)
  have hu (i : Fin 2) : (r i).2.val < 2 := by
    have hi := (r i).2.isLt
    rw [hf i] at hi
    exact hi
  have hd : (r 0).2.val ≠ (r 1).2.val := by
    intro h
    have hR : r 0 = r 1 := by
      rcases e₀ : r 0 with ⟨i,x⟩
      rcases e₁ : r 1 with ⟨k,y⟩
      have hi := hf 0
      have hk := hf 1
      rw [e₀] at hi h
      rw [e₁] at hk h
      change i = 0 at hi
      change k = 0 at hk
      subst i
      subst k
      exact congrArg (fun z : Fin (referenceUV_bareDegree 0 1 0) =>
        (⟨0,z⟩ : JetKernelOneStepInputSlots (referenceUV_bareDegree 0 1))) (Fin.ext h)
    exact zero_ne_one ((bareSource_retainedSlot_injective s) hR)
  have hl (i : Fin 2) :
      referenceUV_bareRetainedWord χ s i = (χ 0, decide ((r i).2.val % 2 = 0)) :=
    Prod.ext (bareSource_retained_chirality χ s i) rfl
  by_cases h₀ : (r 0).2.val = 0
  · have h₁ : (r 1).2.val = 1 := by
      have := hu 1
      omega
    left
    funext i
    fin_cases i <;> simp [hl, h₀, h₁]
  · have h₀' : (r 0).2.val = 1 := by
      have := hu 0
      omega
    have h₁ : (r 1).2.val = 0 := by
      have := hu 1
      omega
    right
    funext i
    fin_cases i <;> simp [hl, h₀', h₁]

private theorem bareSource_twoPerms :
    (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {Equiv.refl _, Equiv.swap 0 1} := by
  classical
  ext π
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  have hne := π.injective.ne (show (0 : Fin 2) ≠ 1 by decide)
  have hfin (k : Fin 2) : k = 0 ∨ k = 1 := by fin_cases k <;> simp
  rcases hfin (π 0) with h₀ | h₀
  · have h₁ : π 1 = 1 := by
      rcases hfin (π 1) with h₁ | h₁
      · exact (hne (h₀.trans h₁.symm)).elim
      · exact h₁
    left
    apply Equiv.ext
    intro i
    fin_cases i
    · exact h₀
    · exact h₁
  · have h₁ : π 1 = 0 := by
      rcases hfin (π 1) with h₁ | h₁
      · exact h₁
      · exact (hne (h₀.trans h₁.symm)).elim
    right
    ext i
    fin_cases i <;> simp [Equiv.swap_apply_left, Equiv.swap_apply_right, h₀, h₁]

/-- At zero coupling a single marked density has both fields retained.
The pinned mass of its signed exterior average is one half in the
ordered native pair, and minus one half in the reversed pair. -/
theorem nativeUVC3TopCoefficient_freeOneSource_mass
    (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width)
    (t : NativeUVC3TopDilation) (h M : ℕ)
    (χ : Fin 1 → Bool) (α : Fin 2 → Bool × Bool) (j : Fin 2 ⊕ Fin 1) :
    nativeUVC3TopCoefficient L width hL hw t h M 0 χ α j Set.univ =
      if α = ![(χ 0, true), (χ 0, false)] then (1/2 : ℂ)
      else if α = ![(χ 0, false), (χ 0, true)] then -(1/2 : ℂ) else 0 := by
  classical
  let v := nativeUVTorusPotential L width hL hw
  let R := referenceUV_bareRetainedWord χ ⟨Finset.univ, bareSource_univ_selection⟩
  let K : Fin 2 → Bool × Bool := ![(χ 0, true), (χ 0, false)]
  let J : Fin 2 → Bool × Bool := ![(χ 0, false), (χ 0, true)]
  let τ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hτ : τ ∉ ({Equiv.refl _} : Finset (Equiv.Perm (Fin 2))) := by
    simp only [Finset.mem_singleton]
    intro ht
    have h0 := congrArg (fun e : Equiv.Perm (Fin 2) => e 0) ht
    simp [τ, Equiv.swap_apply_left] at h0
  have hτs : (τ.sign : ℂ) = -1 := by
    dsimp only [τ]
    rw [Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]
    norm_num
  have hP : (Finset.univ : Finset (Equiv.Perm (Fin 1))) = {Equiv.refl _} := by
    ext σ
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    apply Equiv.ext
    intro i
    exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
  have hterm (π : Equiv.Perm (Fin 2)) :
      (nativeUVC3TopOrderedCoefficient (r := 0) L hL v t h M χ (α ∘ π.symm)
          ((π.sumCongr (Equiv.refl (Fin 1))) j)).map
        (fun x => x ∘ π.sumCongr (Equiv.refl (Fin 1))) Set.univ =
        nativeUVC3TopOrderedCoefficient (r := 0) L hL v t h M χ (α ∘ π.symm)
          ((π.sumCongr (Equiv.refl (Fin 1))) j) Set.univ := by
    have hm : Measurable (fun x : (Fin 2 ⊕ Fin 1) → ℝ × ℝ =>
        x ∘ π.sumCongr (Equiv.refl (Fin 1))) :=
      Measurable.of_eval fun _ => measurable_pi_apply _
    rw [VectorMeasure.map_apply _ hm MeasurableSet.univ, preimage_univ]
  have hv :
      nativeUVC3TopCoefficient L width hL hw t h M 0 χ α j Set.univ =
      (2 : ℂ)⁻¹ * (
        nativeUVC3TopOrderedCoefficient (r := 0) L hL v t h M χ α j Set.univ -
        nativeUVC3TopOrderedCoefficient (r := 0) L hL v t h M χ (α ∘ τ)
          ((τ.sumCongr (Equiv.refl (Fin 1))) j) Set.univ) := by
    unfold nativeUVC3TopCoefficient referenceUV_symmetrizeCoefficient
    simp only [hP, Finset.sum_singleton, smul_apply, smul_eq_mul]
    have hc : χ ∘ (Equiv.refl (Fin 1)).symm = χ := rfl
    rw [hc]
    let B (π : Equiv.Perm (Fin 2)) := nativeUVC3TopOrderedCoefficient (r := 0)
      L hL v t h M χ (α ∘ π.symm) ((π.sumCongr (Equiv.refl (Fin 1))) j)
    change _ * (∑ π : Equiv.Perm (Fin 2), (π.sign : ℂ) *
      (B π).map (fun x => x ∘ π.sumCongr (Equiv.refl (Fin 1))) univ) = _
    have hsum : (∑ π : Equiv.Perm (Fin 2), (π.sign : ℂ) *
        (B π).map (fun x => x ∘ π.sumCongr (Equiv.refl (Fin 1))) univ) =
        ∑ π : Equiv.Perm (Fin 2), (π.sign : ℂ) * B π univ :=
      Finset.sum_congr rfl fun π _ => congrArg ((π.sign : ℂ) * ·) (hterm π)
    rw [hsum]
    have ht : (Equiv.refl (Fin 2)) ∉ ({Equiv.swap 0 1} : Finset (Equiv.Perm (Fin 2))) :=
      fun he => hτ (Finset.mem_singleton.mpr (Finset.mem_singleton.mp he).symm)
    rw [bareSource_twoPerms, Finset.sum_insert ht, Finset.sum_singleton]
    have hτ' : τ.symm = τ := by simp [τ]
    change ( _ : ℂ) * (_ + (τ.sign : ℂ) *
      nativeUVC3TopOrderedCoefficient (r := 0) L hL v t h M χ (α ∘ τ.symm)
        ((τ.sumCongr (Equiv.refl (Fin 1))) j) univ) = _
    rw [hτ', hτs]
    simp [B]
    ring
  rw [hv]
  change _ = if α = K then _ else if α = J then _ else 0
  have hswapK : K ∘ τ = J := by
    funext i
    fin_cases i <;> simp [K, J, τ, Equiv.swap_apply_left, Equiv.swap_apply_right]
  have hswapJ : J ∘ τ = K := by
    funext i
    fin_cases i <;> simp [K, J, τ, Equiv.swap_apply_left, Equiv.swap_apply_right]
  have hττ (i : Fin 2) : τ (τ i) = i :=
    DFunLike.congr_fun (Equiv.swap_swap (0 : Fin 2) 1) i
  have hK (a : Fin 2 → Bool × Bool) : K = a ∘ τ ↔ a = J := by
    constructor
    · intro he
      funext i
      rw [← hswapK, he]
      simp only [Function.comp_apply, hττ]
    · rintro rfl
      exact hswapJ.symm
  have hJ (a : Fin 2 → Bool × Bool) : J = a ∘ τ ↔ a = K := by
    constructor
    · intro he
      funext i
      rw [← hswapJ, he]
      simp only [Function.comp_apply, hττ]
    · rintro rfl
      exact hswapK.symm
  have hne : K ≠ J := fun he => by
    have h0 := congrArg (fun f : Fin 2 → Bool × Bool => (f 0).2) he
    simp [K, J] at h0
  rcases bareSource_retainedWord_pair_cases χ ⟨Finset.univ, bareSource_univ_selection⟩ with hR | hR
  · change R = K at hR
    have hb : (R 0).2 = true := by simp [hR, K]
    have hw' : (R 1).2 = false := by simp [hR, K]
    rw [bareSource_ordered_mass L hL v t h M χ α j 0 1 hb hw',
      bareSource_ordered_mass L hL v t h M χ (α ∘ τ) _ 0 1 hb hw']
    change _ = _
    simp only [show referenceUV_bareRetainedWord χ ⟨Finset.univ, bareSource_univ_selection⟩ = K from hR,
      hK, ite_true]
    by_cases h₁ : α = K
    · subst α
      norm_num [hne, Ne.symm hne]
    · by_cases h₂ : α = J
      · subst α
        norm_num [hne, Ne.symm hne]
      · simp [h₁, h₂, Ne.symm h₁, Ne.symm h₂]
  · change R = J at hR
    have hb : (R 1).2 = true := by simp [hR, J]
    have hw' : (R 0).2 = false := by simp [hR, J]
    rw [bareSource_ordered_mass L hL v t h M χ α j 1 0 hb hw',
      bareSource_ordered_mass L hL v t h M χ (α ∘ τ) _ 1 0 hb hw']
    simp only [show referenceUV_bareRetainedWord χ ⟨Finset.univ, bareSource_univ_selection⟩ = J from hR,
      hJ, one_ne_zero, ite_false]
    by_cases h₁ : α = K
    · subst α
      norm_num [hne, Ne.symm hne]
    · by_cases h₂ : α = J
      · subst α
        norm_num [hne, Ne.symm hne]
      · simp [h₁, h₂, Ne.symm h₁, Ne.symm h₂]

end TiltedIsing.Impl.RG

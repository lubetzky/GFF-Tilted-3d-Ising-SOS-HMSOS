-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedCenteredWordReadout
public import TiltedIsing.Impl.RG.ReferenceUVTorusShellPlacementSupport
import TiltedIsing.Impl.Reference.GMT17PureLocalFirstReadout
import TiltedIsing.Impl.RG.ReferenceUVTorusShellRetainedSlots
import Mathlib.Tactic

/-! # The actual centered pair selects each exterior label once -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- At a fixed mode the scaled source probe reads exactly its two
exterior coordinates with the original Fourier normalization. -/
theorem nativeScaledSourceProbe_phiEmbed
    (D : AdaptedInfraredCutoffData) (w : ℤˣ) (L : ℝ) (n : ℤ × ℤ)
    (hn : n ∈ irModes (packet7InitialRadius D) L) (ζ : ℂ) :
    let c := packet7InitialRadius D
    let m := irDim c L
    let a : Fin m := irEquiv c L (⟨n, hn⟩, w)
    let u : Finset (Fin (2*m)) := {⟨2*a.val, by omega⟩, ⟨2*a.val+1, by omega⟩}
    u.card = 2 ∧ ∀ X : Algebra m,
      (ζ • nativeSourceProbe c L n w w) (phiEmbed X) =
        (ζ * ((L : ℂ)^2 * (-1))) *
          (monomialBasis m).coord u X := by
  classical
  intro c m a u
  have hne : (⟨2*a.val, by omega⟩ : Fin (2*m)) ≠ ⟨2*a.val+1, by omega⟩ := by
    intro h
    have hh := congrArg Fin.val h
    change 2*a.val = 2*a.val+1 at hh
    omega
  refine ⟨by simp [u, hne], fun X => ?_⟩
  have hh : u.map (phiEmb m) = {phiIdx a true, phiIdx a false} := by
    rw [show u = {⟨2*a.val, by omega⟩, ⟨2*a.val+1, by omega⟩} from rfl,
      Finset.map_insert, Finset.map_singleton, Finset.pair_comm]
    rfl
  have hlt := phiIdx_false_lt_true a
  change n ∈ irModes c L at hn
  simp only [nativeSourceProbe, dite_eq_left hn, LinearMap.smul_apply, smul_eq_mul]
  change ζ * (((L : ℂ)^2 *
      (if phiIdx a true < phiIdx a false then 1 else -1)) *
    (basis m).coord {phiIdx a true, phiIdx a false} (phiEmbed X)) = _
  rw [ite_eq_right (not_lt_of_ge hlt.le), ← hh, coord_phiEmbed]
  ring

/-- The exact selected pair is a scalar times its two external
coordinates. The factor includes the single outgoing divisor. -/
theorem nativeOutgoingProbe_phiEmbed
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (L : ℝ) (j : ℕ)
    (hn : ((0 : ℤ), (0 : ℤ)) ∈ irModes (packet7InitialRadius D) L) :
    let c := packet7InitialRadius D
    let m := irDim c L
    let a : Fin m := irEquiv c L (⟨(0,0), hn⟩, w)
    let u : Finset (Fin (2*m)) := {⟨2*a.val, by omega⟩, ⟨2*a.val+1, by omega⟩}
    u.card = 2 ∧ ∀ X : Algebra m,
      nativeOutgoingProbe D g w L (j+1) (phiEmbed X) =
        ((nativeDivisor D g (j+1))⁻¹ * ((L : ℂ)^2 * (-1))) *
          (monomialBasis m).coord u X :=
  nativeScaledSourceProbe_phiEmbed D w L (0,0) hn (nativeDivisor D g (j+1))⁻¹

/-- There are exactly two exterior coordinates in the selected diagonal pair. -/
theorem nativeCenteredPairLabels_card {m : ℕ} (a : Fin m) :
    ({⟨2*a.val, by omega⟩, ⟨2*a.val+1, by omega⟩} : Finset (Fin (2*m))).card = 2 := by
  have hne : (⟨2*a.val, by omega⟩ : Fin (2*m)) ≠ ⟨2*a.val+1, by omega⟩ := by
    intro h
    have hv := congrArg Fin.val h
    change 2*a.val = 2*a.val+1 at hv
    omega
  simp [hne]

/-- Testing a tuple of restored ordinary words in the centered pencil
at a fixed mode selects exactly the placements of the two outgoing labels. Their
weights are the actual external components of the same restored
probes. The covariance is contracted only through the remaining slots. -/
theorem nativeCenteredPair_modeCumulant_eq_uniquePlacements
    {b : ℕ} {f : Fin b → ℕ}
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (L : ℝ)
    (j : ℕ) (x : (ℝ × ℝ) × (ℝ × ℝ)) (τ : ℂ)
    (n : ℤ × ℤ) (hn : n ∈ irModes (packet7InitialRadius D) L) (ζ : ℂ)
    (β : ∀ i, Fin (f i) → Bool × Bool)
    (y : ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ) :
    let c := packet7InitialRadius D
    let m := irDim c L
    let s := c/2
    let T := s*L
    let a : ℂ := (Real.sqrt (s^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let z : Fin m := irEquiv c L (⟨n, hn⟩, w)
    let u : Finset (Fin (2*m)) := {⟨2*z.val, by omega⟩, ⟨2*z.val+1, by omega⟩}
    let ι := u.orderEmbOfFin (nativeCenteredPairLabels_card z)
    let e := fun l => Pi.basisFun ℂ (Fin (2*m)) (ι l)
    let V (i : Fin b) (l : Fin (f i)) :=
      packet7C3RetainedPositionProbe c L T a (β i l) (y i (.inl l))
    let X (i : Fin b) := ExteriorAlgebra.ιMulti ℂ (f i) (V i)
    let C := Matrix.diagonal fun l => nativeReceivingCovariance D g L j l *
      (1 + τ * nativeCenteredCovarianceDirection D g w L j x l)
    let read := (ζ • nativeSourceProbe c L n w w)
    letI : DecidablePred (fun k : ∀ i, Fin (f i) → Option (Fin 2) =>
      referenceUV_hasUniquePlacementLabels k) := Classical.decPred _
    read (phiEmbed (gaussianCovarianceJointCumulant C
      (fun i => splitAlg (substitute (X i))))) =
      ∑ k : {k : (∀ i, Fin (f i) → Option (Fin 2)) // referenceUV_hasUniquePlacementLabels k},
        (∏ i, ∏ l, (k.val i l).elim 1 (fun q => phiGen (V i l) (ι q))) *
          read (phiEmbed (gaussianCovarianceJointCumulant C
            (fun i => nativeCenteredPlacedWord c L T a β k.val e i (y i)))) := by
  classical
  intro c m s T a z u ι e V X C read
  let G := GeneratorSpace m
  let P : G →ₗ[ℂ] G := (Pi.basisFun ℂ (Fin (2*m))).constr ℂ fun l =>
    if l ∈ u then Pi.basisFun ℂ (Fin (2*m)) l else 0
  have hP (v : G) : P v = ∑ q : Fin 2, v (ι q) • e q := by
    conv_lhs => rw [← (Pi.basisFun ℂ (Fin (2*m))).sum_repr v]
    simp only [map_sum, map_smul, Module.Basis.coord_apply, Pi.basisFun_repr, P,
      Module.Basis.constr_basis, smul_ite, smul_zero]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [← Finset.sum_coe_sort u]
    exact Fintype.sum_equiv (u.orderIsoOfFin (nativeCenteredPairLabels_card z)).toEquiv.symm _ _ fun l => by
      change v l.val • Pi.basisFun ℂ (Fin (2*m)) l.val =
        v (ι ((u.orderIsoOfFin (nativeCenteredPairLabels_card z)).symm l)) • e ((u.orderIsoOfFin (nativeCenteredPairLabels_card z)).symm l)
      let I := (u.orderIsoOfFin (nativeCenteredPairLabels_card z)).toEquiv
      have h : ι (I.symm l) = l.val := congrArg Subtype.val (I.apply_symm_apply l)
      change v l.val • Pi.basisFun ℂ (Fin (2*m)) l.val =
        v (ι (I.symm l)) • Pi.basisFun ℂ (Fin (2*m)) (ι (I.symm l))
      rw [h]
  have hread (A : Algebra m) : read (phiEmbed (ExteriorAlgebra.map P A)) = read (phiEmbed A) := by
    obtain ⟨_, h⟩ := nativeScaledSourceProbe_phiEmbed D w L n hn ζ
    change (ζ • nativeSourceProbe c L n w w) (phiEmbed (ExteriorAlgebra.map P A)) =
      (ζ • nativeSourceProbe c L n w w) (phiEmbed A)
    rw [h (ExteriorAlgebra.map P A), h A]
    apply congrArg (fun z : ℂ => (ζ * ((L : ℂ)^2 * (-1))) * z)
    have hp (l : Fin (2*m)) :
        P (Pi.basisFun ℂ (Fin (2*m)) l) = (if l ∈ u then (1 : ℂ) else 0) •
          Pi.basisFun ℂ (Fin (2*m)) l := by
      unfold P
      rw [Module.Basis.constr_basis]
      split_ifs <;> simp
    have hcoord : (monomialBasis m).coord u ∘ₗ (ExteriorAlgebra.map P).toLinearMap =
        (monomialBasis m).coord u := by
      apply (monomialBasis m).ext
      intro q
      have hq : ExteriorAlgebra.map P (monomialBasis m q) =
          (∏ l ∈ q, if l ∈ u then (1 : ℂ) else 0) • monomialBasis m q := by
        rw [monomialBasis_eq_ιMulti_self, ExteriorAlgebra.map_apply_ιMulti]
        simp only [Function.comp_def, ← Pi.basisFun_apply, hp]
        let E (l : Fin q.card) := Pi.basisFun ℂ (Fin (2*m)) (q.orderEmbOfFin rfl l)
        let W (l : Fin q.card) : ℂ := if q.orderEmbOfFin rfl l ∈ u then 1 else 0
        refine ((ExteriorAlgebra.ιMulti ℂ q.card).toMultilinearMap.map_smul_univ W E).trans ?_
        change _ • ExteriorAlgebra.ιMulti ℂ q.card E = _ • ExteriorAlgebra.ιMulti ℂ q.card E
        congr 1
        rw [← Finset.prod_coe_sort q]
        exact Fintype.prod_equiv (Finset.orderIsoOfFin q rfl).toEquiv _ _ fun _ => rfl
      change (monomialBasis m).coord u (ExteriorAlgebra.map P (monomialBasis m q)) =
        (monomialBasis m).coord u (monomialBasis m q)
      rw [hq, map_smul]
      by_cases hu : q = u
      · subst q
        rw [Finset.prod_eq_one (fun l hl => ite_eq_left hl), one_smul]
      · simp [Module.Basis.coord_apply, hu]
    exact DFunLike.congr_fun hcoord A
  let R := (LinearMap.id : G →ₗ[ℂ] G).prodMap P
  let v (i : Fin b) (l : Fin (f i)) := nativeCenteredFastProbe c L T a (β i l) (y i (.inl l))
  let ψ (i : Fin b) (l : Fin (f i)) (q : Fin 2) := phiGen (V i l) (ι q)
  have hword (i : Fin b) :
      ExteriorAlgebra.map R (splitAlg (substitute (X i))) =
        ExteriorAlgebra.ιMulti ℂ (f i) (fun l => (v i l, ∑ q, ψ i l q • e q)) := by
    simp only [X, substitute, splitAlg, ExteriorAlgebra.map_apply_ιMulti, Function.comp_apply]
    congr 1
    funext l
    change R ((LinearMap.prod xiGen phiGen) (shiftGen
      (packet7C3RetainedPositionProbe c L T a (β i l) (y i (.inl l))))) = _
    rw [nativeCentered_split_shift_retainedProbe]
    change (v i l, P (phiGen (V i l))) = _
    rw [hP]
  rw [← hread, ← gaussianCovarianceJointCumulant_map_external C P]
  change read (phiEmbed (gaussianCovarianceJointCumulant C
    (fun i => ExteriorAlgebra.map R (splitAlg (substitute (X i)))))) = _
  simp_rw [hword]
  rw [referenceUV_shellCumulant_expand_retainedAssignments C f v e ψ, map_sum, map_sum]
  simp only [map_smul, smul_eq_mul]
  let F (k : ∀ i, Fin (f i) → Option (Fin 2)) :=
    (∏ i, ∏ l, (k i l).elim 1 (ψ i l)) *
      read (phiEmbed (gaussianCovarianceJointCumulant C
        (fun i => nativeCenteredPlacedWord c L T a β k e i (y i))))
  change (∑ k, F k) =
    ∑ k : {k : (∀ i, Fin (f i) → Option (Fin 2)) // referenceUV_hasUniquePlacementLabels k},
      F k.val
  rw [← Finset.subtype_univ, Finset.sum_subtype_eq_sum_filter F]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro k hk hnot
  have hu : ¬ referenceUV_hasUniquePlacementLabels k := fun h =>
    hnot (Finset.mem_filter.mpr ⟨hk,h⟩)
  unfold referenceUV_hasUniquePlacementLabels at hu
  push_neg at hu
  obtain ⟨l, hl⟩ := hu
  let K (i : Fin b) (j : Fin (f i)) := (k i j).map ι
  have hm (p : Σ i, Fin (f i)) : K p.1 p.2 = some (ι l) ↔ k p.1 p.2 = some l := by
    cases hk : k p.1 p.2 <;> simp [K, hk, ι.injective.eq_iff]
  have hmem : ι l ∈ u := Finset.orderEmbOfFin_mem u (nativeCenteredPairLabels_card z) l
  have hK : (Finset.univ.filter (fun p : Σ i, Fin (f i) => K p.1 p.2 = some (ι l))).card ≠
      if ι l ∈ u then 1 else 0 := by
    simpa only [hm, ite_eq_left hmem] using hl
  have hz := referenceUV_shellPlacement_coord_eq_zero_of_multiplicity_ne C f v K u (ι l) hK
  simp only [K, Option.elim_map, Function.comp_def] at hz
  have hc (Y : Algebra m) : read (phiEmbed Y) =
      (ζ * ((L : ℂ)^2 * (-1))) * (monomialBasis m).coord u Y :=
    (nativeScaledSourceProbe_phiEmbed D w L n hn ζ).2 Y
  unfold F
  rw [hc]
  change (monomialBasis m).coord u (gaussianCovarianceJointCumulant C
    (fun i => nativeCenteredPlacedWord c L T a β k e i (y i))) = 0 at hz
  rw [hz, mul_zero, mul_zero]

/-- Testing a tuple of restored ordinary words in the centered pencil
selects exactly the placements of the two outgoing labels. Their
weights are the actual external components of the same restored
probes. The covariance is contracted only through the remaining slots. -/
theorem nativeCenteredPair_cumulant_eq_uniquePlacements
    {b : ℕ} {f : Fin b → ℕ}
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (L : ℝ)
    (j : ℕ) (x : (ℝ × ℝ) × (ℝ × ℝ)) (τ : ℂ)
    (hn : ((0 : ℤ), (0 : ℤ)) ∈ irModes (packet7InitialRadius D) L)
    (β : ∀ i, Fin (f i) → Bool × Bool)
    (y : ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ) :
    let c := packet7InitialRadius D
    let m := irDim c L
    let s := c/2
    let T := s*L
    let a : ℂ := (Real.sqrt (s^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let z : Fin m := irEquiv c L (⟨(0,0), hn⟩, w)
    let u : Finset (Fin (2*m)) := {⟨2*z.val, by omega⟩, ⟨2*z.val+1, by omega⟩}
    let ι := u.orderEmbOfFin (nativeCenteredPairLabels_card z)
    let e := fun l => Pi.basisFun ℂ (Fin (2*m)) (ι l)
    let V (i : Fin b) (l : Fin (f i)) :=
      packet7C3RetainedPositionProbe c L T a (β i l) (y i (.inl l))
    let X (i : Fin b) := ExteriorAlgebra.ιMulti ℂ (f i) (V i)
    let C := Matrix.diagonal fun l => nativeReceivingCovariance D g L j l *
      (1 + τ * nativeCenteredCovarianceDirection D g w L j x l)
    let read := nativeOutgoingProbe D g w L (j+1)
    letI : DecidablePred (fun k : ∀ i, Fin (f i) → Option (Fin 2) =>
      referenceUV_hasUniquePlacementLabels k) := Classical.decPred _
    read (phiEmbed (gaussianCovarianceJointCumulant C
      (fun i => splitAlg (substitute (X i))))) =
      ∑ k : {k : (∀ i, Fin (f i) → Option (Fin 2)) // referenceUV_hasUniquePlacementLabels k},
        (∏ i, ∏ l, (k.val i l).elim 1 (fun q => phiGen (V i l) (ι q))) *
          read (phiEmbed (gaussianCovarianceJointCumulant C
            (fun i => nativeCenteredPlacedWord c L T a β k.val e i (y i)))) :=
  nativeCenteredPair_modeCumulant_eq_uniquePlacements D g w L j x τ (0,0) hn
    (nativeDivisor D g (j+1))⁻¹ β y

end TiltedIsing.Impl.Reference.Packet7R1

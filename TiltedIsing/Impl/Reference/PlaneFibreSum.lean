-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneFibre
public import TiltedIsing.Impl.Reference.PlaneFibreLattice
public import TiltedIsing.Impl.Reference.PlaneDatumAlternated
import Mathlib.Tactic

/-! # The sum over the lattice data of a fixed tuple of plane blocks

Step (b4-datum). Fix a tuple of plane blocks `(col v, U v, dirs v)` of the degrees
`d v + 2`. The lattice term `datumTerm` of a lattice datum `Dd` and a tuple of slot permutations
`πin` is the alternation over the output of the Wick sign times the degree factors times the
lattice routed sum with the signed plane leaf symbols read through `πin` as leaves. The lattice
terms vanish outside the image of the map `planeFibreMap` from the plane data `(K, π')`
(`datumTerm_eq_zero_of_not_range`), and this map is injective (`planeFibreMap_injective`). Hence
the sum over the lattice data is the sum over the plane data
(`hasSum_datumTerm_of_planeFibre`): if the lattice term of a plane datum does not depend on `π'`,
the sum over the lattice data is the sum over the retained subsets, each counted `∏ (d v + 2)!`
times. -/

public section

open Classical MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters

/-- The summand of `planeLabelTerm` for the block data `(col, U, dirs)` of degree `n`, read at `N`
slots through the permutation `π`, with the sign of `π`. -/
@[expose] noncomputable def blockPermLeaf (D : AdaptedInfraredCutoffData) {n : ℕ}
    (col : Fin n → Bool × Bool) (U : VectorMeasure ((Fin n ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (dirs : Fin n → List (Fin 2)) (N : ℕ) (π : Equiv.Perm (Fin N)) (β : Fin N → Fin 4)
    (p : Fin N → ℝ × ℝ) : ℂ :=
  if h : n = N then
    (Equiv.Perm.sign π : ℂ) *
      planeColourLeaf (r := 0) (f := fun _ => n) (v := 0) D col U dirs
        (fun x => β (π (Fin.cast h x))) (fun x => p (π (Fin.cast h x)))
  else 0

theorem datum_external_pos {r : ℕ} (Dd : JetKernelOneStepColorDatum r) :
    0 < Dd.external := by
  have := Dd.nonconstant
  change 2 ≤ Dd.external at this
  omega

/-- The lattice term of a datum `Dd` and a tuple of slot permutations `πin`, for the plane leaf
symbols of the blocks `(colb v, Ub v, dirb v)`. -/
@[expose] noncomputable def datumTerm (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ) (j : ℕ) {r : ℕ}
    (cc : ℕ → ℂ) {fb : Fin (r + 1) → ℕ} (colb : ∀ v, Fin (fb v) → Bool × Bool)
    (Ub : ∀ v, VectorMeasure ((Fin (fb v) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (dirb : ∀ v, Fin (fb v) → List (Fin 2)) {m : ℕ} (α : Fin (m + 2) → Fin 4)
    (u : Fin (m + 2) → ℝ × ℝ) (Dd : JetKernelOneStepColorDatum (r + 1))
    (πin : ∀ v, Equiv.Perm (Fin (Dd.degree v + 2))) : ℂ :=
  if hext : Dd.external = m + 2 then
    (Dd.external.factorial : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin Dd.external), (Equiv.Perm.sign π : ℂ) *
      (Dd.family.wickSign * ((∏ v, cc (Dd.degree v + 2)) *
        latticeRoutedSumT D z j (datum_external_pos Dd) Dd.family
          (fun k => α (finCongr hext (π k))) (fun k => u (finCongr hext (π k)))
          Dd.degree Dd.length
          (fun v β' p' => blockPermLeaf D (colb v) (Ub v) (dirb v) (Dd.degree v + 2) (πin v) β' p')
          (latticeDatumMask Dd)))
  else 0

section Fibre

variable (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ) (j : ℕ) {r : ℕ} {d : Fin (r + 1) → ℕ}
  (cc : ℕ → ℂ) (β : ∀ v, Fin (d v + 2) → Bool × Bool)
  (U : ∀ v, VectorMeasure ((Fin (d v + 2) ⊕ Fin 0) → ℝ × ℝ) ℂ)
  (dirs : ∀ v, Fin (d v + 2) → List (Fin 2)) {m : ℕ}
  (α : Fin (m + 2) → Fin 4) (u : Fin (m + 2) → ℝ × ℝ)

/-- The lattice datum and the slot permutations of a plane datum `(K, π')`. -/
@[expose] noncomputable def planeFibreMap (hfe : ∀ v, Even (d v + 2))
    (p : NativePositionRetainedSubset (fun v => d v + 2) β ×
      ∀ v, Equiv.Perm (Fin (d v + 2))) :
    Σ Dd : JetKernelOneStepColorDatum (r + 1), ∀ v, Equiv.Perm (Fin (Dd.degree v + 2)) :=
  ⟨planeLatticeDatum p.1 p.2 hfe, fun v => (p.2 v).symm⟩

theorem planeFibreMap_injective (hfe : ∀ v, Even (d v + 2)) :
    Function.Injective (planeFibreMap β hfe) := by
  rintro ⟨K, π'⟩ ⟨K', π''⟩ h
  have h1 := (Sigma.mk.inj_iff.mp h).1
  have h2 : (fun v => (π' v).symm) = fun v => (π'' v).symm :=
    eq_of_heq (Sigma.mk.inj_iff.mp h).2
  have h3 : π' = π'' := funext fun v => by simpa using congrArg Equiv.symm (congrFun h2 v)
  subst h3
  exact Prod.ext (planeLatticeDatum_injective π' hfe h1) rfl

/-- The lattice term vanishes outside the image of the plane data. -/
theorem datumTerm_eq_zero_of_not_range (hfe : ∀ v, Even (d v + 2))
    (x : Σ Dd : JetKernelOneStepColorDatum (r + 1), ∀ v, Equiv.Perm (Fin (Dd.degree v + 2)))
    (hx : x ∉ Set.range (planeFibreMap β hfe)) :
    datumTerm D z j cc β U dirs α u x.1 x.2 = 0 := by
  obtain ⟨Dd, πin⟩ := x
  unfold datumTerm
  by_cases hext : Dd.external = m + 2
  swap
  · rw [dite_eq_right hext]
  rw [dite_eq_left hext]
  have hLRS : ∃ v₀, ∀ β' ℓ, latticeDatumMask Dd v₀ β' →
      blockPermLeaf D (β v₀) (U v₀) (dirs v₀) (Dd.degree v₀ + 2) (πin v₀) β' ℓ = 0 := by
    obtain ⟨ap, deg, ret, sel, col, bal, nc, ev⟩ := Dd
    dsimp only at πin ⊢
    by_cases hdeg : deg = d
    · subst hdeg
      by_cases hcol : ∀ v y, col v y = !(β v ((πin v).symm y)).2
      · exfalso
        apply hx
        obtain ⟨K, hK⟩ := exists_planeLatticeDatum (β := β) (fun v => (πin v).symm) hfe
          (ap := ap) sel col bal nc hcol
        refine ⟨(K, fun v => (πin v).symm), ?_⟩
        unfold planeFibreMap
        exact Sigma.ext hK (heq_of_eq (funext fun v => Equiv.symm_symm _))
      · push_neg at hcol
        obtain ⟨v₀, y₀, hy₀⟩ := hcol
        refine ⟨v₀, fun β' ℓ hmask => ?_⟩
        unfold blockPermLeaf
        rw [dif_pos rfl]
        refine mul_eq_zero_of_right _ ?_
        unfold planeColourLeaf
        rw [if_neg]
        intro hc
        apply hy₀
        have hy := congrArg Prod.snd (hc ((πin v₀).symm y₀))
        simp only [planeColourOfLabel, packet7C3NativeModeColour, Bool.not_eq_eq_eq_not,
          Fin.cast_eq_self, Equiv.apply_symm_apply] at hy
        have hm := hmask y₀
        cases hb : (β v₀ ((πin v₀).symm y₀)).2 <;> cases hc2 : col v₀ y₀ <;>
          simp_all
    · obtain ⟨v₀, hv⟩ : ∃ v, deg v ≠ d v := by
        by_contra hh
        push_neg at hh
        exact hdeg (funext hh)
      refine ⟨v₀, fun β' ℓ _ => ?_⟩
      unfold blockPermLeaf
      rw [dif_neg (by omega)]
  obtain ⟨v₀, hv₀⟩ := hLRS
  have h0 : ∀ (a : Fin Dd.external → Fin 4) (b : Fin Dd.external → ℝ × ℝ),
      latticeRoutedSumT D z j (datum_external_pos Dd) Dd.family a b Dd.degree Dd.length
        (fun v β' p' => blockPermLeaf D (β v) (U v) (dirs v) (Dd.degree v + 2) (πin v) β' p')
        (latticeDatumMask Dd) = 0 :=
    fun a b => latticeRoutedSumT_eq_zero_of_mask D z j _ _ a b _ _ _ _ v₀ hv₀
  simp only [h0, mul_zero, Finset.sum_const_zero]

/-- The sum over the lattice data of a function that vanishes outside the image of the plane data
is the sum over the retained subsets of its common value on the fibres, counted with multiplicity. -/
theorem hasSum_planeFibre {E : Type*} [NormedAddCommGroup E] (hfe : ∀ v, Even (d v + 2))
    (T : (Σ Dd : JetKernelOneStepColorDatum (r + 1),
      ∀ v, Equiv.Perm (Fin (Dd.degree v + 2))) → E)
    (hrange : ∀ x, x ∉ Set.range (planeFibreMap β hfe) → T x = 0)
    (κ : NativePositionRetainedSubset (fun v => d v + 2) β → E)
    (hind : ∀ (K : NativePositionRetainedSubset (fun v => d v + 2) β)
      (π' : ∀ v, Equiv.Perm (Fin (d v + 2))), T (planeFibreMap β hfe (K, π')) = κ K) :
    HasSum (fun Dd : JetKernelOneStepColorDatum (r + 1) => ∑ πin : (∀ v, Equiv.Perm (Fin (Dd.degree v + 2))), T ⟨Dd, πin⟩)
      (∑ K : NativePositionRetainedSubset (fun v => d v + 2) β,
        Fintype.card (∀ v, Equiv.Perm (Fin (d v + 2))) • κ K) := by
  have hT : HasSum T (∑ p, T (planeFibreMap β hfe p)) :=
    ((planeFibreMap_injective β hfe).hasSum_iff hrange).mp (hasSum_fintype _)
  have hs := hT.sigma (fun Dd => hasSum_fintype _)
  convert hs using 1
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun K _ => ?_
  simp only [hind, Finset.sum_const, Finset.card_univ]

/-- The sum over the lattice data of the lattice terms is the sum over the retained subsets of the
common value `κ K` of the lattice terms of the plane data `(K, π')`, each counted `∏ (d v + 2)!`
times. -/
theorem hasSum_datumTerm_of_planeFibre (hfe : ∀ v, Even (d v + 2))
    (κ : NativePositionRetainedSubset (fun v => d v + 2) β → ℂ)
    (hind : ∀ (K : NativePositionRetainedSubset (fun v => d v + 2) β)
      (π' : ∀ v, Equiv.Perm (Fin (d v + 2))),
      datumTerm D z j cc β U dirs α u (planeLatticeDatum K π' hfe) (fun v => (π' v).symm) = κ K) :
    HasSum (fun Dd : JetKernelOneStepColorDatum (r + 1) =>
        ∑ πin : (∀ v, Equiv.Perm (Fin (Dd.degree v + 2))), datumTerm D z j cc β U dirs α u Dd πin)
      (∑ K : NativePositionRetainedSubset (fun v => d v + 2) β,
        (∏ v, ((d v + 2).factorial : ℂ)) * κ K) := by
  let T : (Σ Dd : JetKernelOneStepColorDatum (r + 1),
      ∀ v, Equiv.Perm (Fin (Dd.degree v + 2))) → ℂ := fun x => datumTerm D z j cc β U dirs α u x.1 x.2
  have hT : HasSum T (∑ p, T (planeFibreMap β hfe p)) :=
    ((planeFibreMap_injective β hfe).hasSum_iff
      (datumTerm_eq_zero_of_not_range D z j cc β U dirs α u hfe)).mp (hasSum_fintype _)
  have hs := hT.sigma (fun Dd => hasSum_fintype _)
  convert hs using 1
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun K _ => ?_
  have h1 : ∀ π' : (∀ v, Equiv.Perm (Fin (d v + 2))), T (planeFibreMap β hfe (K, π')) = κ K :=
    fun π' => hind K π'
  simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_prod]

/-- A sum over the permutations of `Fin a` is the sum over the permutations of `Fin b`, if
the summands agree under the conjugation by `finCongr`. -/
theorem sum_perm_finCongr {a b : ℕ} (h : a = b) (F : Equiv.Perm (Fin a) → ℂ)
    (G : Equiv.Perm (Fin b) → ℂ)
    (hFG : ∀ π : Equiv.Perm (Fin a), F π = G ((finCongr h).permCongr π)) :
    ∑ π, F π = ∑ π, G π := by
  rw [← Equiv.sum_comp (finCongr h).permCongr G]
  exact Finset.sum_congr rfl fun π _ => hFG π

/-- The lattice routed sum of the plane leaf symbols read through the slot permutations `π'⁻¹`, with
the colour mask of the datum, is the product of the signs of `π'` times the lattice routed sum of
the plane colour leaves with the trivial mask. -/
theorem latticeRoutedSumT_block_eq (hfe : ∀ v, Even (d v + 2))
    (K : NativePositionRetainedSubset (fun v => d v + 2) β)
    (π' : ∀ v, Equiv.Perm (Fin (d v + 2)))
    (a : Fin (planeLatticeDatum K π' hfe).external → Fin 4)
    (b : Fin (planeLatticeDatum K π' hfe).external → ℝ × ℝ) :
    latticeRoutedSumT D z j (datum_external_pos (planeLatticeDatum K π' hfe))
        (planeLatticeDatum K π' hfe).family a b (planeLatticeDatum K π' hfe).degree
        (planeLatticeDatum K π' hfe).length
        (fun v β' p' => blockPermLeaf D (β v) (U v) (dirs v)
          ((planeLatticeDatum K π' hfe).degree v + 2) ((π' v).symm) β' p')
        (latticeDatumMask (planeLatticeDatum K π' hfe)) =
      (∏ v, (Equiv.Perm.sign (π' v) : ℂ)) *
        latticeRoutedSumT D z j (planeLatticeDatum_external_pos K π' hfe)
          (planeLatticeDatum K π' hfe).family a b d (planeLatticeDatum_length K π' hfe)
          (fun v (β' : Fin (d v + 2) → Fin 4) (ℓ : Fin (d v + 2) → ℝ × ℝ) =>
            planeColourLeaf (f := fun v => d v + 2) D (v := v) (β v) (U v) (dirs v)
              (fun x : Fin (d v + 2) => β' ((π' v).symm x))
              (fun x : Fin (d v + 2) => ℓ ((π' v).symm x)))
          (fun _ _ => True) := by
  have hleaf : (fun (v : Fin (r + 1)) (β' : Fin (d v + 2) → Fin 4) (p' : Fin (d v + 2) → ℝ × ℝ) =>
      blockPermLeaf D (β v) (U v) (dirs v) (d v + 2) ((π' v).symm) β' p') =
      fun v β' p' => (Equiv.Perm.sign (π' v) : ℂ) *
        planeColourLeaf (f := fun v => d v + 2) D (v := v) (β v) (U v) (dirs v)
          (fun x : Fin (d v + 2) => β' ((π' v).symm x))
          (fun x : Fin (d v + 2) => p' ((π' v).symm x)) := by
    funext v β' p'
    unfold blockPermLeaf
    rw [dite_eq_left rfl, Equiv.Perm.sign_symm]
    rfl
  have h1 := latticeRoutedSumT_mul_const D z j (planeLatticeDatum_external_pos K π' hfe)
    (planeLatticeDatum K π' hfe).family a b d (planeLatticeDatum_length K π' hfe)
    (fun v => (Equiv.Perm.sign (π' v) : ℂ))
    (fun v (β' : Fin (d v + 2) → Fin 4) (ℓ : Fin (d v + 2) → ℝ × ℝ) =>
      planeColourLeaf (f := fun v => d v + 2) D (v := v) (β v) (U v) (dirs v)
        (fun x : Fin (d v + 2) => β' ((π' v).symm x))
        (fun x : Fin (d v + 2) => ℓ ((π' v).symm x)))
    (latticeDatumMask (planeLatticeDatum K π' hfe))
  have h2 := latticeRoutedSumT_datum_mask D z j K π' hfe U dirs a b
  change latticeRoutedSumT D z j (planeLatticeDatum_external_pos K π' hfe)
      (planeLatticeDatum K π' hfe).family a b d (planeLatticeDatum_length K π' hfe)
      (fun (v : Fin (r + 1)) (β' : Fin (d v + 2) → Fin 4) (p' : Fin (d v + 2) → ℝ × ℝ) =>
        blockPermLeaf D (β v) (U v) (dirs v) (d v + 2) ((π' v).symm) β' p')
      (latticeDatumMask (planeLatticeDatum K π' hfe)) = _
  rw [hleaf, h1, h2]

theorem fibre_algebra {ι : Type*} [Fintype ι] (sgn L : ι → ℂ) (N P W cc sp F C POT : ℂ)
    (hN : N ≠ 0) (hP : P ≠ 0)
    (halt : N / P * POT = F * (W * sp) * (C * ∑ x, sgn x * L x)) :
    N⁻¹ * (∑ x, sgn x * (W * (cc * (sp * L x)))) * (F * (C * P)) = cc * POT := by
  have h1 : ∑ x, sgn x * (W * (cc * (sp * L x))) = W * cc * sp * ∑ x, sgn x * L x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [h1]
  field_simp
  field_simp at halt
  linear_combination (-cc) * halt

/-- The lattice term of a plane datum `(K, π')` is, up to the constants, the output term of the plane
rows of `K`: it does not depend on `π'`. -/
theorem datumTerm_planeLatticeDatum
    (g : ℂ) (hzj : z j = nativeStepRatio D g j) (hz : ‖nativeStepRatio D g j‖ ≤ 1 / 2)
    (K : NativePositionRetainedSubset (fun v => d v + 2) β)
    (π' : ∀ v, Equiv.Perm (Fin (d v + 2))) (hfe : ∀ v, Even (d v + 2))
    [∀ v, IsFiniteMeasure (U v).variation]
    (anchor : Fin K.degree ⊕ Fin 0) (factor : ℂ) (root : Fin (r + 1))
    (hint : ∀ H : JetKernelOneStepWickHistories K.occurrences.blackVertex
        K.occurrences.whiteVertex,
      Integrable (fun p : PlacedBlocks (fun v => d v + 2) (fun _ => 0) ×
          (Fin H.1.val.toList.length → ℝ × ℝ) =>
        1 * (factor * planeHistoryDensityAt D g j K.occurrences K.pick
          (fun i => (β (K.pick (.inl i)).1 (K.pick (.inl i)).2).1)
          (fun i => (β (K.pick (.inr (.inl i))).1 (K.pick (.inr (.inl i))).2).1) dirs H.1.val H.2.val
          (nativePositionHistoryPlacement K.occurrences K.pick H root p.1 p.2)))
        ((referenceUV_coefficientProduct U).variation.prod
          (Measure.pi fun _ : Fin H.1.val.toList.length => (volume : Measure (ℝ × ℝ)))))
    (hflav : ∀ v, PlaneFlavourNeutral D (β v)) (hdeg : K.degree = m + 2)
    (hκ : ∑ k, planeRetainedMomenta (fun x => α (Fin.cast hdeg x))
      (fun x => u (Fin.cast hdeg x)) k = 0)
    (hcons : ∑ i, infraredPhysicalMomenta D.shell.p α u i = 0) :
    datumTerm D z j cc β U dirs α u (planeLatticeDatum K π' hfe) (fun v => (π' v).symm) *
        (factor * ((((((packet7InitialRadius D / 2) ^ 2 : ℝ) : ℂ) ^ r) *
          ((((packet7C3Parameters D).sqrtDisc : ℂ) / ((packet7InitialRadius D / 2 : ℝ) : ℂ)) ^
            K.pairs)) * ∏ v, ((d v + 2).factorial : ℂ))) =
      (∏ v, cc (d v + 2)) * planeOutputTerm D K.colors
        (planeHistoryRowSum D g j K.occurrences K.pick root
          (fun i => (β (K.pick (.inl i)).1 (K.pick (.inl i)).2).1)
          (fun i => (β (K.pick (.inr (.inl i))).1 (K.pick (.inr (.inl i))).2).1) dirs
          (noSource r) anchor U factor)
        (K.directions dirs) (fun x => α (Fin.cast hdeg x)) (fun x => u (Fin.cast hdeg x)) := by
  have hexp := planeLatticeDatum_external K π' hfe
  have hext : (planeLatticeDatum K π' hfe).external = m + 2 := hexp.trans hdeg
  have hcons' : ∑ i, infraredPhysicalMomenta D.shell.p (fun x => α (Fin.cast hdeg x))
      (fun x => u (Fin.cast hdeg x)) i = 0 := by
    rw [← hcons]
    exact Fintype.sum_equiv (finCongr hdeg) _ _ (fun i => rfl)
  have halt := planeOutputTerm_eq_latticeAlternated D g z j hzj hz K π' hfe U dirs anchor factor
    root hint hflav (fun x => α (Fin.cast hdeg x)) (fun x => u (Fin.cast hdeg x)) hκ hcons'
  unfold datumTerm
  rw [dite_eq_left hext]
  have hblk := fun (π : Equiv.Perm (Fin (planeLatticeDatum K π' hfe).external)) =>
    latticeRoutedSumT_block_eq D z j β U dirs hfe K π'
      (fun k => α (finCongr hext (π k))) (fun k => u (finCongr hext (π k)))
  simp only [hblk]
  have hSP : ∑ π : Equiv.Perm (Fin (planeLatticeDatum K π' hfe).external),
      (Equiv.Perm.sign π : ℂ) *
        latticeRoutedSumT D z j (planeLatticeDatum_external_pos K π' hfe)
          (planeLatticeDatum K π' hfe).family
          (fun k => α (finCongr hext (π k))) (fun k => u (finCongr hext (π k)))
          d (planeLatticeDatum_length K π' hfe)
          (fun v (β' : Fin (d v + 2) → Fin 4) (ℓ : Fin (d v + 2) → ℝ × ℝ) =>
            planeColourLeaf (f := fun v => d v + 2) D (v := v) (β v) (U v) (dirs v)
              (fun x : Fin (d v + 2) => β' ((π' v).symm x))
              (fun x : Fin (d v + 2) => ℓ ((π' v).symm x)))
          (fun _ _ => True) =
      ∑ π : Equiv.Perm (Fin K.degree), (Equiv.Perm.sign π : ℂ) *
        latticeRoutedSumT D z j (planeLatticeDatum_external_pos K π' hfe)
          (planeLatticeDatum K π' hfe).family
          (fun i => α (Fin.cast hdeg (π (finCongr hexp i))))
          (fun i => u (Fin.cast hdeg (π (finCongr hexp i))))
          d (planeLatticeDatum_length K π' hfe)
          (fun v (β' : Fin (d v + 2) → Fin 4) (ℓ : Fin (d v + 2) → ℝ × ℝ) =>
            planeColourLeaf (f := fun v => d v + 2) D (v := v) (β v) (U v) (dirs v)
              (fun x : Fin (d v + 2) => β' ((π' v).symm x))
              (fun x : Fin (d v + 2) => ℓ ((π' v).symm x)))
          (fun _ _ => True) := by
    refine sum_perm_finCongr hexp _ _ fun π => ?_
    rw [Equiv.Perm.sign_permCongr]
    congr 2
  have hN : ((planeLatticeDatum K π' hfe).external.factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hP : (∏ v, ((d v + 2).factorial : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun v _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hdN : jetKernelOneStepDatumNormalization (planeLatticeDatum K π' hfe).family =
      ((planeLatticeDatum K π' hfe).external.factorial : ℂ) / ∏ v, ((d v + 2).factorial : ℂ) := by
    unfold jetKernelOneStepDatumNormalization
    congr 1
    exact Finset.prod_congr rfl fun v _ => by rw [planeLatticeDatum_length]
  have hs : (((∏ v, Equiv.Perm.sign (π' v) : ℤˣ) : ℤ) : ℂ) =
      ∏ v, (Equiv.Perm.sign (π' v) : ℂ) := by
    simp [Units.coe_prod]
  rw [hdN, hs, ← hSP] at halt
  exact fibre_algebra _ _ _ _ _ _ _ _ _ _ hN hP halt

/-- The number of slots of a retained subset: the retained degree plus twice the number of pairs. -/
theorem sum_degree_add_pairs (K : NativePositionRetainedSubset (fun v => d v + 2) β) :
    ∑ v, (d v + 2) = K.degree + 2 * K.pairs := by
  have h := Fintype.card_congr K.pick
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma] at h
  omega

theorem packet7C3_sqrtDisc_ne_zero (D : AdaptedInfraredCutoffData) :
    (packet7C3Parameters D).sqrtDisc ≠ 0 := by
  have hΔ : (packet7C3Parameters D).discriminant = (referenceLatticeOrientedMatrix D).det :=
    packet7C3_discriminant_eq D
  unfold GMT20Parameters.sqrtDisc
  rw [hΔ]
  exact (Real.sqrt_pos.mpr (referenceLatticeOriented_det_pos D)).ne'

/-- The sum over the lattice data of the lattice terms of a fixed tuple of plane blocks is the sum
over the retained subsets of the output term of the plane rows, times the product of the degree
factors and divided by the constants of the plane identity. -/
theorem hasSum_datumTerm_planeOutput
    (g : ℂ) (hzj : z j = nativeStepRatio D g j) (hz : ‖nativeStepRatio D g j‖ ≤ 1 / 2)
    (hfe : ∀ v, Even (d v + 2)) [∀ v, IsFiniteMeasure (U v).variation]
    (root : Fin (r + 1)) (factor : ℂ) (hfactor : factor ≠ 0)
    (hint : ∀ K : NativePositionRetainedSubset (fun v => d v + 2) β, K.degree = m + 2 →
      ∀ H : JetKernelOneStepWickHistories K.occurrences.blackVertex K.occurrences.whiteVertex,
      Integrable (fun p : PlacedBlocks (fun v => d v + 2) (fun _ => 0) ×
          (Fin H.1.val.toList.length → ℝ × ℝ) =>
        1 * (factor * planeHistoryDensityAt D g j K.occurrences K.pick
          (fun i => (β (K.pick (.inl i)).1 (K.pick (.inl i)).2).1)
          (fun i => (β (K.pick (.inr (.inl i))).1 (K.pick (.inr (.inl i))).2).1) dirs H.1.val H.2.val
          (nativePositionHistoryPlacement K.occurrences K.pick H root p.1 p.2)))
        ((referenceUV_coefficientProduct U).variation.prod
          (Measure.pi fun _ : Fin H.1.val.toList.length => (volume : Measure (ℝ × ℝ)))))
    (hflav : ∀ v, PlaneFlavourNeutral D (β v))
    (hκ : ∀ (K : NativePositionRetainedSubset (fun v => d v + 2) β) (hdeg : K.degree = m + 2),
      ∑ k, planeRetainedMomenta (fun x => α (Fin.cast hdeg x))
        (fun x => u (Fin.cast hdeg x)) k = 0)
    (hcons : ∑ i, infraredPhysicalMomenta D.shell.p α u i = 0) :
    HasSum (fun Dd : JetKernelOneStepColorDatum (r + 1) =>
        ∑ πin : (∀ v, Equiv.Perm (Fin (Dd.degree v + 2))), datumTerm D z j cc β U dirs α u Dd πin)
      (∑ K : NativePositionRetainedSubset (fun v => d v + 2) β,
        if hdeg : K.degree = m + 2 then
          (∏ v, cc (d v + 2)) * planeOutputTerm D K.colors
            (planeHistoryRowSum D g j K.occurrences K.pick root
              (fun i => (β (K.pick (.inl i)).1 (K.pick (.inl i)).2).1)
              (fun i => (β (K.pick (.inr (.inl i))).1 (K.pick (.inr (.inl i))).2).1) dirs
              (noSource r) (.inl ⟨0, K.degree_pos⟩) U factor)
            (K.directions dirs) (fun x => α (Fin.cast hdeg x)) (fun x => u (Fin.cast hdeg x)) /
          (factor * (((((packet7InitialRadius D / 2) ^ 2 : ℝ) : ℂ) ^ r) *
            ((((packet7C3Parameters D).sqrtDisc : ℂ) /
              ((packet7InitialRadius D / 2 : ℝ) : ℂ)) ^ K.pairs)))
        else 0) := by
  have hs : (0 : ℝ) < packet7InitialRadius D / 2 := packet7C3PositionScale_pos D
  have hsq : (packet7C3Parameters D).sqrtDisc ≠ 0 := packet7C3_sqrtDisc_ne_zero D
  have hCne : ∀ K : NativePositionRetainedSubset (fun v => d v + 2) β,
      ((((packet7InitialRadius D / 2) ^ 2 : ℝ) : ℂ) ^ r) *
        ((((packet7C3Parameters D).sqrtDisc : ℂ) / ((packet7InitialRadius D / 2 : ℝ) : ℂ)) ^
          K.pairs) ≠ 0 := by
    intro K
    refine mul_ne_zero (pow_ne_zero _ ?_) (pow_ne_zero _ (div_ne_zero ?_ ?_))
    · exact_mod_cast (pow_pos hs 2).ne'
    · exact_mod_cast hsq
    · exact_mod_cast hs.ne'
  have hP : (∏ v, ((d v + 2).factorial : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun v _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  let κ : NativePositionRetainedSubset (fun v => d v + 2) β → ℂ := fun K =>
    if hdeg : K.degree = m + 2 then
      (∏ v, cc (d v + 2)) * planeOutputTerm D K.colors
        (planeHistoryRowSum D g j K.occurrences K.pick root
          (fun i => (β (K.pick (.inl i)).1 (K.pick (.inl i)).2).1)
          (fun i => (β (K.pick (.inr (.inl i))).1 (K.pick (.inr (.inl i))).2).1) dirs
          (noSource r) (.inl ⟨0, K.degree_pos⟩) U factor)
        (K.directions dirs) (fun x => α (Fin.cast hdeg x)) (fun x => u (Fin.cast hdeg x)) /
      (factor * (((((packet7InitialRadius D / 2) ^ 2 : ℝ) : ℂ) ^ r) *
        ((((packet7C3Parameters D).sqrtDisc : ℂ) / ((packet7InitialRadius D / 2 : ℝ) : ℂ)) ^
          K.pairs)) * ∏ v, ((d v + 2).factorial : ℂ))
    else 0
  have hind : ∀ (K : NativePositionRetainedSubset (fun v => d v + 2) β)
      (π' : ∀ v, Equiv.Perm (Fin (d v + 2))),
      datumTerm D z j cc β U dirs α u (planeLatticeDatum K π' hfe) (fun v => (π' v).symm) =
        κ K := by
    intro K π'
    by_cases hdeg : K.degree = m + 2
    · simp only [κ, dif_pos hdeg]
      have hk := datumTerm_planeLatticeDatum D z j cc β U dirs α u g hzj hz K π' hfe
        (.inl ⟨0, K.degree_pos⟩) factor root (hint K hdeg) hflav hdeg (hκ K hdeg) hcons
      rw [eq_div_iff (mul_ne_zero (mul_ne_zero hfactor (hCne K)) hP)]
      linear_combination hk
    · simp only [κ, dif_neg hdeg]
      unfold datumTerm
      rw [dite_eq_right]
      rw [planeLatticeDatum_external]
      exact hdeg
  have h := hasSum_datumTerm_of_planeFibre D z j cc β U dirs α u hfe κ hind
  convert h using 1
  refine Finset.sum_congr rfl fun K _ => ?_
  by_cases hdeg : K.degree = m + 2
  · simp only [κ, dif_pos hdeg]
    field_simp [hfactor, hCne K, hP]
  · simp only [κ, dif_neg hdeg, mul_zero]

/-- The same for blocks of arbitrary degrees `fb v ≥ 2`. -/
theorem hasSum_datumTerm_planeOutput_gen
    (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ) (j : ℕ) {r : ℕ} (cc : ℕ → ℂ) {m : ℕ}
    (α : Fin (m + 2) → Fin 4) (u : Fin (m + 2) → ℝ × ℝ)
    (g : ℂ) (hzj : z j = nativeStepRatio D g j) (hz : ‖nativeStepRatio D g j‖ ≤ 1 / 2)
    {fb : Fin (r + 1) → ℕ} (hfb : ∀ v, 2 ≤ fb v) (hfe : ∀ v, Even (fb v))
    (colb : ∀ v, Fin (fb v) → Bool × Bool)
    (Ub : ∀ v, VectorMeasure ((Fin (fb v) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ v, IsFiniteMeasure (Ub v).variation] (dirb : ∀ v, Fin (fb v) → List (Fin 2))
    (root : Fin (r + 1)) (factor : ℂ) (hfactor : factor ≠ 0)
    (hint : ∀ K : NativePositionRetainedSubset fb colb, K.degree = m + 2 →
      ∀ H : JetKernelOneStepWickHistories K.occurrences.blackVertex K.occurrences.whiteVertex,
      Integrable (fun p : PlacedBlocks fb (fun _ => 0) ×
          (Fin H.1.val.toList.length → ℝ × ℝ) =>
        1 * (factor * planeHistoryDensityAt D g j K.occurrences K.pick
          (fun i => (colb (K.pick (.inl i)).1 (K.pick (.inl i)).2).1)
          (fun i => (colb (K.pick (.inr (.inl i))).1 (K.pick (.inr (.inl i))).2).1) dirb H.1.val H.2.val
          (nativePositionHistoryPlacement K.occurrences K.pick H root p.1 p.2)))
        ((referenceUV_coefficientProduct Ub).variation.prod
          (Measure.pi fun _ : Fin H.1.val.toList.length => (volume : Measure (ℝ × ℝ)))))
    (hflav : ∀ v, PlaneFlavourNeutral D (colb v))
    (hκ : ∀ (K : NativePositionRetainedSubset fb colb) (hdeg : K.degree = m + 2),
      ∑ k, planeRetainedMomenta (fun x => α (Fin.cast hdeg x))
        (fun x => u (Fin.cast hdeg x)) k = 0)
    (hcons : ∑ i, infraredPhysicalMomenta D.shell.p α u i = 0) :
    HasSum (fun Dd : JetKernelOneStepColorDatum (r + 1) =>
        ∑ πin : (∀ v, Equiv.Perm (Fin (Dd.degree v + 2))), datumTerm D z j cc colb Ub dirb α u Dd πin)
      (∑ K : NativePositionRetainedSubset fb colb,
        if hdeg : K.degree = m + 2 then
          (∏ v, cc (fb v)) * planeOutputTerm D K.colors
            (planeHistoryRowSum D g j K.occurrences K.pick root
              (fun i => (colb (K.pick (.inl i)).1 (K.pick (.inl i)).2).1)
              (fun i => (colb (K.pick (.inr (.inl i))).1 (K.pick (.inr (.inl i))).2).1) dirb
              (noSource r) (.inl ⟨0, K.degree_pos⟩) Ub factor)
            (K.directions dirb) (fun x => α (Fin.cast hdeg x)) (fun x => u (Fin.cast hdeg x)) /
          (factor * (((((packet7InitialRadius D / 2) ^ 2 : ℝ) : ℂ) ^ r) *
            ((((packet7C3Parameters D).sqrtDisc : ℂ) /
              ((packet7InitialRadius D / 2 : ℝ) : ℂ)) ^ K.pairs)))
        else 0) := by
  obtain ⟨d, hd⟩ : ∃ d : Fin (r + 1) → ℕ, ∀ v, fb v = d v + 2 :=
    ⟨fun v => fb v - 2, fun v => by have := hfb v; show fb v = fb v - 2 + 2; omega⟩
  obtain rfl : fb = fun v => d v + 2 := funext hd
  exact hasSum_datumTerm_planeOutput D z j cc colb Ub dirb α u g hzj hz hfe root factor hfactor
    hint hflav hκ hcons

end Fibre

end TiltedIsing.Impl.Reference.Packet7R1

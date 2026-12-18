-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalPairLimit
import Mathlib.Tactic

/-!
# The leg factor of the local quartic readout

Clause (i) of the construction lemma at the first step, quartic readout. The
quartic readout `ŵ_4` of `GMT17PureLocalBeta` is the coordinate of the four-generator monomial
`T = {φ̂^-_A, φ̂^+_A, φ̂^-_B, φ̂^+_B}` (`A = (p₀, +)`, `B = (p₀, -)`, `p₀ = (π/L, π/L)`), weighted by
`L⁶`. On a formal monomial `S` of the tuple cumulant, the coordinate of the mapped legs is computed
here through a fixed four-generator algebra: the diagonal map that keeps the coordinates in `T`
(and removes the phase of the root) does not change the `T` coordinate (`coord_map_diagMap`,
neutrality `prod_modePhase_quadSet`), and it factors through the fixed embedding `ψ_L` of the four
labels `(φ^-_+, φ^+_+, φ^-_-, φ^+_-)`, whose top monomial is the readout monomial
(`map_quadEmbed_top`; the two orders of `A, B` differ by an even block swap). The result is the
explicit factor `quadFactor` (`L⁸ coord_T(legs) = quadFactor`), the coordinate of
`Π_k e^{± i p₀·y_{v_k}} e_{code(ℓ_k)}` in the fixed algebra.

## Statement

* `coord_quadSet_map_quadEmbed` (PROVEN): `coord_T (map ψ_L Y) = coord_univ Y`.
* `coord_quadSet_map_monomial` (PROVEN): `L⁸ coord_T(map M_τ (b_S)) =
 quadFactor r p₀ (x_τ - x_c) S` for every grid root `c`.
* `norm_quadFactor_le`, `continuous_quadFactor` (PROVEN): the factor is bounded by a constant of
 `S` and continuous in the momentum and the positions.
-/

@[expose] public section

open Filter Topology
open scoped BigOperators

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

namespace GMT20Parameters

variable (P : GMT20Parameters) (c0 : ℝ)

/-- The slot of a leg in the fixed four-generator algebra: `(φ^-_+, φ^+_+, φ^-_-, φ^+_-) ↦ 0,1,2,3`;
the legs `ψ^+_+ ψ^-_+ ψ^+_- ψ^-_-` have slots `1, 0, 3, 2`. -/
def quadCode (ℓ : Fin 4) : Fin (2 * 2) :=
  Fin.cast (by norm_num : 4 = 2 * 2) ((![1, 0, 3, 2] : Fin 4 → Fin 4) ℓ)

/-- The signed momentum of a leg: `p` for `ψ^+`, `-p` for `ψ^-`. -/
def legMom (ℓ : Fin 4) (p : ℝ × ℝ) : ℝ × ℝ := if legPlus ℓ then p else -p

/-- The external generator of a slot at the mode `(0,0)`. -/
noncomputable def quadLabel {L : ℝ} (h0 : ((0 : ℤ), (0 : ℤ)) ∈ irModes c0 L) (j : Fin (2 * 2)) :
    Fin (2 * irDim c0 L) :=
  legIndex c0 (decide (j.val % 2 = 1)) (if j.val < 2 then 1 else -1) ⟨(0, 0), h0⟩

theorem quadLabel_code {L : ℝ} (h0 : ((0 : ℤ), (0 : ℤ)) ∈ irModes c0 L) (ℓ : Fin 4) :
    quadLabel c0 h0 (quadCode ℓ) = legIndex c0 (legPlus ℓ) (legChir ℓ) ⟨(0, 0), h0⟩ := by
  fin_cases ℓ <;> rfl

theorem legIndex_inj {L : ℝ} {p p' : Bool} {w w' : ℤˣ} {n n' : {n // n ∈ irModes c0 L}}
    (h : legIndex c0 p w n = legIndex c0 p' w' n') : p = p' ∧ w = w' ∧ n = n' := by
  have hv := congrArg Fin.val h
  rw [legIndex_val, legIndex_val] at hv
  have ha : (irEquiv c0 L (n, w)).val = (irEquiv c0 L (n', w')).val := by
    cases p <;> cases p' <;> simp at hv <;> omega
  have hp : p = p' := by
    cases p <;> cases p' <;> simp at hv <;> first | rfl | omega
  have hnw := (irEquiv c0 L).injective (Fin.ext ha)
  exact ⟨hp, (Prod.ext_iff.mp hnw).2, (Prod.ext_iff.mp hnw).1⟩

/-- The embedding `ψ_L` of the fixed four-generator space onto the readout generators. -/
noncomputable def quadEmbed {L : ℝ} (h0 : ((0 : ℤ), (0 : ℤ)) ∈ irModes c0 L) :
    GeneratorSpace 2 →ₗ[ℂ] GeneratorSpace (irDim c0 L) :=
  (Pi.basisFun ℂ (Fin (2 * 2))).constr ℂ fun j => (Pi.single (quadLabel c0 h0 j) 1 :
    GeneratorSpace (irDim c0 L))

theorem quadEmbed_single {L : ℝ} (h0 : ((0 : ℤ), (0 : ℤ)) ∈ irModes c0 L) (j : Fin (2 * 2)) :
    quadEmbed c0 h0 (Pi.single j 1) = Pi.single (quadLabel c0 h0 j) 1 := by
  rw [show (Pi.single j (1 : ℂ) : GeneratorSpace 2) = Pi.basisFun ℂ (Fin (2 * 2)) j from
    (Pi.basisFun_apply ℂ _ _).symm, quadEmbed, Module.Basis.constr_basis]

theorem quadSet_eq {L : ℝ} (h0 : ((0 : ℤ), (0 : ℤ)) ∈ irModes c0 L) :
    quadSet (irEquiv c0 L (⟨(0, 0), h0⟩, 1)) (irEquiv c0 L (⟨(0, 0), h0⟩, -1)) =
      {legIndex c0 false 1 ⟨(0, 0), h0⟩, legIndex c0 true 1 ⟨(0, 0), h0⟩,
        legIndex c0 false (-1) ⟨(0, 0), h0⟩, legIndex c0 true (-1) ⟨(0, 0), h0⟩} := by
  simp only [quadSet, phiIdx'_eq_legIndex]

theorem legIndex_mem_quadSet_iff {L : ℝ} (h0 : ((0 : ℤ), (0 : ℤ)) ∈ irModes c0 L) (p : Bool)
    (w : ℤˣ) (n : {n // n ∈ irModes c0 L}) :
    legIndex c0 p w n ∈ quadSet (irEquiv c0 L (⟨(0, 0), h0⟩, 1))
        (irEquiv c0 L (⟨(0, 0), h0⟩, -1)) ↔ n = ⟨(0, 0), h0⟩ := by
  rw [quadSet_eq]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (h | h | h | h) <;> exact (legIndex_inj c0 h).2.2
  · rintro rfl
    rcases Int.units_eq_one_or w with rfl | rfl <;> cases p <;> simp

/-- The four labels in their fixed order. -/
noncomputable def quadLabelFun {L : ℝ} (h0 : ((0 : ℤ), (0 : ℤ)) ∈ irModes c0 L) :
    Fin 4 → Fin (2 * irDim c0 L) := fun k => quadLabel c0 h0 (Fin.cast (by norm_num) k)

/-- **The top monomial goes to the readout monomial** (PROVEN). -/
theorem map_quadEmbed_top {L : ℝ} (h0 : ((0 : ℤ), (0 : ℤ)) ∈ irModes c0 L) :
    ExteriorAlgebra.map (quadEmbed c0 h0) (monomialBasis 2 Finset.univ) =
      monomialBasis _ (quadSet (irEquiv c0 L (⟨(0, 0), h0⟩, 1))
        (irEquiv c0 L (⟨(0, 0), h0⟩, -1))) := by
  have hcard : (Finset.univ : Finset (Fin (2 * 2))).card = 4 := by simp
  have hid : StrictMono (fun k : Fin 4 => (Fin.cast (by norm_num) k : Fin (2 * 2))) :=
    fun a b h => h
  rw [monomialBasis_eq_ιMulti hcard hid (fun _ => Finset.mem_univ _),
    ExteriorAlgebra.map_apply_ιMulti]
  have hfun : (quadEmbed c0 h0 ∘ fun k : Fin 4 =>
      (Pi.single (Fin.cast (by norm_num) k : Fin (2 * 2)) 1 : GeneratorSpace 2)) =
      fun k => (Pi.single (quadLabelFun c0 h0 k) 1 : GeneratorSpace (irDim c0 L)) := by
    funext k
    simp only [Function.comp_apply, quadEmbed_single, quadLabelFun]
  rw [hfun]
  set A := irEquiv c0 L (⟨(0, 0), h0⟩, 1)
  set B := irEquiv c0 L (⟨(0, 0), h0⟩, -1)
  have hval : ∀ k : Fin 4, (quadLabelFun c0 h0 k).val =
      2 * (if k.val < 2 then A.val else B.val) + k.val % 2 := by
    intro k
    fin_cases k <;> simp [quadLabelFun, quadLabel, legIndex_val, A, B]
  have hAB : A.val ≠ B.val := by
    intro h
    have h1 := congrArg (fun x => ((x.2 : ℤˣ) : ℤ)) ((irEquiv c0 L).injective (Fin.ext h))
    norm_num at h1
  have hT : quadSet A B = {quadLabelFun c0 h0 0, quadLabelFun c0 h0 1, quadLabelFun c0 h0 2,
      quadLabelFun c0 h0 3} := by
    rw [quadSet_eq]; rfl
  have hTcard : (quadSet A B).card = 4 := quadSet_card (fun h => hAB (congrArg Fin.val h))
  rcases lt_or_gt_of_ne hAB with hlt | hlt
  · have hmono : StrictMono (quadLabelFun c0 h0) := by
      refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_
      rw [Fin.lt_def, hval, hval]
      fin_cases i <;> simp <;> omega
    rw [monomialBasis_eq_ιMulti hTcard hmono (fun k => by rw [hT]; fin_cases k <;> simp)]
  · set σ : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
    have hσ : Equiv.Perm.sign σ = 1 := by
      simp only [σ, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 2),
        Equiv.Perm.sign_swap (by decide : (1 : Fin 4) ≠ 3)]
      decide
    have hσv : ∀ k : Fin 4, (σ k).val = (k.val + 2) % 4 := by
      intro k
      fin_cases k <;> rfl
    have hmono : StrictMono (quadLabelFun c0 h0 ∘ σ) := by
      refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_
      rw [Function.comp_apply, Function.comp_apply, Fin.lt_def, hval, hval, hσv, hσv]
      fin_cases i <;> simp <;> omega
    rw [monomialBasis_eq_ιMulti hTcard hmono (fun k => by
      rw [hT]; simp only [Function.comp_apply]
      generalize σ k = m
      fin_cases m <;> simp)]
    have hperm := (ExteriorAlgebra.ιMulti ℂ 4).map_perm
      (fun k => (Pi.single (quadLabelFun c0 h0 k) 1 : GeneratorSpace (irDim c0 L))) σ
    rw [hσ, one_smul] at hperm
    exact hperm.symm

/-- **The readout coordinate through the fixed algebra** (PROVEN). -/
theorem coord_quadSet_map_quadEmbed {L : ℝ} (h0 : ((0 : ℤ), (0 : ℤ)) ∈ irModes c0 L)
    (Y : Grassmann.Algebra 2) :
    (monomialBasis _).coord (quadSet (irEquiv c0 L (⟨(0, 0), h0⟩, 1))
        (irEquiv c0 L (⟨(0, 0), h0⟩, -1))) (ExteriorAlgebra.map (quadEmbed c0 h0) Y) =
      (monomialBasis 2).coord Finset.univ Y := by
  have hAB : irEquiv c0 L (⟨(0, 0), h0⟩, 1) ≠ irEquiv c0 L (⟨(0, 0), h0⟩, -1) := by
    intro h
    have h1 := congrArg (fun x => ((x.2 : ℤˣ) : ℤ)) ((irEquiv c0 L).injective h)
    norm_num at h1
  rw [coord_map_eq_sum, Finset.sum_eq_single Finset.univ]
  · rw [map_quadEmbed_top, Module.Basis.coord_apply (monomialBasis (irDim c0 L)),
      Module.Basis.repr_self, Finsupp.single_eq_same, mul_one]
  · intro U _ hU
    have hcard : U.card ≠ (quadSet (irEquiv c0 L (⟨(0, 0), h0⟩, 1))
        (irEquiv c0 L (⟨(0, 0), h0⟩, -1))).card := by
      rw [quadSet_card hAB]
      intro h
      apply hU
      rw [← Finset.card_eq_iff_eq_univ, h]
      simp
    rw [TwoBlock.monomialBasis_eq_ιMulti_self, ExteriorAlgebra.map_apply_ιMulti,
      coord_ιMulti_eq_zero_of_card_ne _ (Ne.symm hcard), mul_zero]
  · simp

/-! ### The leg factor -/

/-- The phase-removing projection onto the readout generators at the root `c`. -/
noncomputable def quadTheta {L : ℝ} {N : ℕ} (h0 : ((0 : ℤ), (0 : ℤ)) ∈ irModes c0 L)
    (c : Fin N × Fin N) (i : Fin (2 * irDim c0 L)) : ℂ :=
  if i ∈ quadSet (irEquiv c0 L (⟨(0, 0), h0⟩, 1)) (irEquiv c0 L (⟨(0, 0), h0⟩, -1)) then
    (translationModePhase c0 L N c i)⁻¹ else 0

theorem prod_quadTheta {L : ℝ} {N : ℕ} (h0 : ((0 : ℤ), (0 : ℤ)) ∈ irModes c0 L)
    (c : Fin N × Fin N) :
    ∏ i ∈ quadSet (irEquiv c0 L (⟨(0, 0), h0⟩, 1)) (irEquiv c0 L (⟨(0, 0), h0⟩, -1)),
      quadTheta c0 h0 c i = 1 := by
  rw [Finset.prod_congr rfl fun i hi => by rw [quadTheta, ite_eq_left hi], Finset.prod_inv_distrib,
    prod_modePhase_quadSet, inv_one]

theorem samplePhase_div_eq_phaseExp {L : ℝ} (hL : L ≠ 0) {N : ℕ} (hN : 0 < N) (n : ℤ × ℤ)
    (j j' : Fin N × Fin N) :
    samplePhase N n j' * (samplePhase N n j)⁻¹ =
      phaseExp (adaptedMode L n) (samplePoint L N j' - samplePoint L N j) :=
  samplePhase_div L hL N hN n j j'

/-- **The projected leg** (PROVEN). -/
theorem diagMap_quadTheta_legExternal {L : ℝ} (hL : L ≠ 0) {N : ℕ} (hN : 0 < N)
    (h0 : ((0 : ℤ), (0 : ℤ)) ∈ irModes c0 L) (c : Fin N × Fin N) (ℓ : Fin 4) (j : Fin N × Fin N) :
    diagMap (quadTheta c0 h0 c) (legExternal c0 L N ℓ j) =
      quadEmbed c0 h0 ((((L : ℂ) ^ 2)⁻¹ * phaseExp (legMom ℓ (adaptedMode L (0, 0)))
        (samplePoint L N j - samplePoint L N c)) • Pi.single (quadCode ℓ) 1) := by
  rw [map_smul, quadEmbed_single, quadLabel_code]
  ext i
  obtain ⟨p', w', n', rfl⟩ := legIndex_surjective c0 i
  rw [diagMap_apply, legExternal_apply_legIndex, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  unfold quadTheta
  by_cases hm : legPlus ℓ = p' ∧ legChir ℓ = w'
  · obtain ⟨hp, hw⟩ := hm
    subst hp hw
    by_cases hn : n' = ⟨(0, 0), h0⟩
    · subst hn
      rw [ite_eq_left ((legIndex_mem_quadSet_iff c0 h0 _ _ _).mpr rfl), ite_eq_left rfl,
        ite_eq_left ⟨rfl, rfl⟩, modePhase_legIndex, mul_one, probeCoeff]
      have ePlus : phaseExp (adaptedMode L (0, 0)) (samplePoint L N j - samplePoint L N c) =
          samplePhase N (0, 0) j * (samplePhase N (0, 0) c)⁻¹ :=
        (samplePhase_div_eq_phaseExp hL hN _ c j).symm
      have eMinus : phaseExp (-adaptedMode L (0, 0)) (samplePoint L N j - samplePoint L N c) =
          samplePhase N (0, 0) c * (samplePhase N (0, 0) j)⁻¹ := by
        rw [samplePhase_div_eq_phaseExp hL hN]
        simp only [phaseExp, momentumPairing, Prod.fst_neg, Prod.snd_neg, Prod.fst_sub,
          Prod.snd_sub]
        ring_nf
      unfold legMom
      cases hpl : legPlus ℓ
      · simp only [Bool.false_eq_true, ite_false, inv_inv, eMinus]
        ring
      · simp only [ite_true, ePlus]
        ring
    · rw [ite_eq_right (fun h => hn ((legIndex_mem_quadSet_iff c0 h0 _ _ _).mp h)),
        ite_eq_right (fun h => hn (legIndex_inj c0 h).2.2), zero_mul, mul_zero]
  · rw [ite_eq_right hm, mul_zero, ite_eq_right (fun h => hm ⟨(legIndex_inj c0 h).1.symm,
      (legIndex_inj c0 h).2.1.symm⟩), mul_zero]

/-- The leg factor of the quartic readout on a formal monomial `S` at momentum `p`. -/
noncomputable def quadFactor (r : ℕ) (p : ℝ × ℝ) (Y : Fin (r + 1) → ℝ × ℝ)
    (S : Finset (Fin (2 * (2 * (r + 1))))) : ℂ :=
  if h : S.card = 4 then
    (monomialBasis 2).coord Finset.univ (ExteriorAlgebra.ιMulti ℂ 4 fun k =>
      phaseExp (legMom (quarticLeg (occOf r (S.orderEmbOfFin h k))) p)
        (Y (quarticOwner r (occOf r (S.orderEmbOfFin h k)))) •
        (Pi.single (quadCode (quarticLeg (occOf r (S.orderEmbOfFin h k)))) 1 : GeneratorSpace 2))
  else 0

/-- The momentum-free constant of the quartic leg factor. -/
noncomputable def quadConst (r : ℕ) (S : Finset (Fin (2 * (2 * (r + 1))))) : ℂ :=
  if h : S.card = 4 then
    (monomialBasis 2).coord Finset.univ (ExteriorAlgebra.ιMulti ℂ 4 fun k =>
      (Pi.single (quadCode (quarticLeg (occOf r (S.orderEmbOfFin h k)))) 1 : GeneratorSpace 2))
  else 0

theorem norm_quadFactor_le (r : ℕ) (p : ℝ × ℝ) (Y : Fin (r + 1) → ℝ × ℝ)
    (S : Finset (Fin (2 * (2 * (r + 1))))) : ‖quadFactor r p Y S‖ ≤ ‖quadConst r S‖ := by
  unfold quadFactor quadConst
  split_ifs with h
  · rw [AlternatingMap.map_smul_univ, map_smul, smul_eq_mul, norm_mul, norm_prod]
    simp [norm_phaseExp]
  · simp

theorem continuous_quadFactor (r : ℕ) (S : Finset (Fin (2 * (2 * (r + 1))))) :
    Continuous fun x : (ℝ × ℝ) × (Fin (r + 1) → ℝ × ℝ) => quadFactor r x.1 x.2 S := by
  unfold quadFactor
  split_ifs with h
  · have hv : ∀ k : Fin 4, Continuous fun x : (ℝ × ℝ) × (Fin (r + 1) → ℝ × ℝ) =>
        phaseExp (legMom (quarticLeg (occOf r (S.orderEmbOfFin h k))) x.1)
          (x.2 (quarticOwner r (occOf r (S.orderEmbOfFin h k)))) •
          (Pi.single (quadCode (quarticLeg (occOf r (S.orderEmbOfFin h k)))) 1 :
            GeneratorSpace 2) := by
      intro k
      have hm : Continuous fun x : (ℝ × ℝ) × (Fin (r + 1) → ℝ × ℝ) =>
          legMom (quarticLeg (occOf r (S.orderEmbOfFin h k))) x.1 := by
        unfold legMom; split_ifs <;> fun_prop
      have hy : Continuous fun x : (ℝ × ℝ) × (Fin (r + 1) → ℝ × ℝ) =>
          x.2 (quarticOwner r (occOf r (S.orderEmbOfFin h k))) :=
        (continuous_apply (quarticOwner r (occOf r (S.orderEmbOfFin h k)))).comp continuous_snd
      exact (continuous_phaseExp.comp (hm.prodMk hy)).smul continuous_const
    exact coordContinuous_ιMulti hv Finset.univ
  · exact continuous_const

theorem quadSet_card_eq_four {L : ℝ} (h0 : ((0 : ℤ), (0 : ℤ)) ∈ irModes c0 L) :
    (quadSet (irEquiv c0 L (⟨(0, 0), h0⟩, 1)) (irEquiv c0 L (⟨(0, 0), h0⟩, -1))).card = 4 := by
  refine quadSet_card fun h => ?_
  have h1 := congrArg (fun x => ((x.2 : ℤˣ) : ℤ)) ((irEquiv c0 L).injective h)
  norm_num at h1

/-- **The quartic coordinate of a mapped formal monomial** (PROVEN). -/
theorem coord_quadSet_map_monomial {L : ℝ} (hL : L ≠ 0) {N : ℕ} (hN : 0 < N)
    (h0 : ((0 : ℤ), (0 : ℤ)) ∈ irModes c0 L) (r : ℕ) (τ : Fin (r + 1) → Fin N × Fin N)
    (c : Fin N × Fin N) (S : Finset (Fin (2 * (2 * (r + 1))))) :
    ((L : ℂ) ^ 2) ^ 4 * (monomialBasis _).coord (quadSet (irEquiv c0 L (⟨(0, 0), h0⟩, 1))
        (irEquiv c0 L (⟨(0, 0), h0⟩, -1)))
        (ExteriorAlgebra.map (tupleExternalMap c0 L N r τ) (monomialBasis _ S)) =
      quadFactor r (adaptedMode L (0, 0)) (fun v => samplePoint L N (τ v) - samplePoint L N c) S := by
  set T := quadSet (irEquiv c0 L (⟨(0, 0), h0⟩, 1)) (irEquiv c0 L (⟨(0, 0), h0⟩, -1))
  have hL2 : ((L : ℂ) ^ 2) ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hL)
  rw [← one_mul ((monomialBasis _).coord T _), ← prod_quadTheta c0 h0 c, ← coord_map_diagMap]
  by_cases h : S.card = 4
  · rw [monomialBasis_eq_ιMulti h (S.orderEmbOfFin h).strictMono
      (fun k => Finset.orderEmbOfFin_mem S h k), ExteriorAlgebra.map_apply_ιMulti,
      ExteriorAlgebra.map_apply_ιMulti]
    have hvec : (⇑(diagMap (quadTheta c0 h0 c)) ∘ ⇑(tupleExternalMap c0 L N r τ) ∘ fun k =>
        (Pi.single (S.orderEmbOfFin h k) 1 : GeneratorSpace (2 * (r + 1)))) =
        ⇑(quadEmbed c0 h0) ∘ fun k => (((L : ℂ) ^ 2)⁻¹ * phaseExp
          (legMom (quarticLeg (occOf r (S.orderEmbOfFin h k))) (adaptedMode L (0, 0)))
          (samplePoint L N (τ (quarticOwner r (occOf r (S.orderEmbOfFin h k)))) -
            samplePoint L N c)) •
          (Pi.single (quadCode (quarticLeg (occOf r (S.orderEmbOfFin h k)))) 1 : GeneratorSpace 2) := by
      funext k
      simp only [Function.comp_apply, tupleExternalMap_apply_single]
      exact diagMap_quadTheta_legExternal c0 hL hN h0 c _ _
    rw [hvec, ← ExteriorAlgebra.map_apply_ιMulti, coord_quadSet_map_quadEmbed]
    simp only [mul_smul]
    rw [AlternatingMap.map_smul_univ, map_smul, smul_eq_mul, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hL2, one_pow, one_mul]
    unfold quadFactor
    rw [dite_eq_left h]
  · have hcard : T.card ≠ S.card := by rw [quadSet_card_eq_four]; exact Ne.symm h
    rw [TwoBlock.monomialBasis_eq_ιMulti_self, ExteriorAlgebra.map_apply_ιMulti,
      ExteriorAlgebra.map_apply_ιMulti, coord_ιMulti_eq_zero_of_card_ne _ hcard, mul_zero]
    unfold quadFactor
    rw [dite_eq_right h]

end GMT20Parameters

end TiltedIsing.Impl.Reference

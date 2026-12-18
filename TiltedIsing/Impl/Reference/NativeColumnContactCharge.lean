-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeContactReadback
public import TiltedIsing.Impl.Reference.NativeContactProbeGain
import all TiltedIsing.Impl.Reference.NativeSourceSymmetry
import TiltedIsing.Impl.Reference.LabelledRetainedTranslation
import TiltedIsing.Impl.Reference.NativeSuccessorTrimWords
import all TiltedIsing.Impl.RG.O4ReferenceSourceCharge
import all TiltedIsing.Impl.Reference.NativeContactReadback
import all TiltedIsing.Impl.Reference.NativeSeedProbeMass
import Mathlib.Tactic

/-! # Charge of the strictly ordered same-sign quadratic contacts -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- With distinct chiralities a same-sign quadratic monomial has nontrivial
native charge at every pair of retained modes. -/
theorem repr_sameSignMixedPair_eq_zero_of_nativeChargeMap_eq
    {c L : ℝ} {Y : Alg (irDim c L)} (hY : nativeChargeMap c L Y = Y)
    (u v : IRPair c L) (h : u.2 ≠ v.2) (p : Bool) :
    (basis _).repr Y {phiIdx (irEquiv c L u) p, phiIdx (irEquiv c L v) p} = 0 := by
  have hne : phiIdx (irEquiv c L u) p ≠ phiIdx (irEquiv c L v) p := by
    intro he
    exact h (congrArg Prod.snd ((irEquiv c L).injective (phiIdx_inj.mp he).1))
  apply repr_eq_zero_of_nativeChargeMap_eq hY
  rw [Finset.prod_pair hne, nativeChargeWeight_eq, chargeWeight_phi, chargeWeight_phi]
  simp only [modeWeight, Equiv.symm_apply_apply, chiralityWeight]
  rcases Int.units_eq_one_or u.2 with hu | hu <;> rcases Int.units_eq_one_or v.2 with hv | hv
  · exact absurd (hu.trans hv.symm) h
  · rw [hu, hv]
    cases p <;> norm_num
  · rw [hu, hv]
    cases p <;> norm_num
  · exact absurd (hu.trans hv.symm) h

/-- The canonical ordering excludes two identical colours. Consequently
a same-sign contact surviving that ordering has distinct chiralities. -/
theorem nativePositionStrictSameSignContact_chirality_ne (β : Fin 2 → Bool × Bool)
    (h : nativePositionLocalColorIndex (β 0) < nativePositionLocalColorIndex (β 1))
    (hp : (β 0).2 = (β 1).2) : (β 0).1 ≠ (β 1).1 := by
  intro he
  have hz : β 0 = β 1 := Prod.ext he hp
  exact (ne_of_lt h) (congrArg nativePositionLocalColorIndex hz)

/-- Same-sign probes at opposite antiperiodic momenta are translation neutral. -/
theorem sameSignOppositeModePair_neutral
    (c L T : ℝ) (n m : ℤ × ℤ) (hn : n ∈ irModes c L) (hm : m ∈ irModes c L)
    (h₁ : n.1 + m.1 = -1) (h₂ : n.2 + m.2 = -1)
    (v w : ℤˣ) (p : Bool)
    (hne : phiIdx (irEquiv c L (⟨n, hn⟩, v)) p ≠ phiIdx (irEquiv c L (⟨m, hm⟩, w)) p) :
    ∀ z, (∏ k ∈ ({phiIdx (irEquiv c L (⟨n, hn⟩, v)) p,
      phiIdx (irEquiv c L (⟨m, hm⟩, w)) p} : Finset (Fin (4*irDim c L))),
      nativeCenteredRetainedTranslation c L T z k) = 1 := by
  intro z
  rw [Finset.prod_insert (by simpa using hne), Finset.prod_singleton,
    kineticTranslation_phiIdx, kineticTranslation_phiIdx, ← Complex.exp_add, ← Complex.exp_zero]
  congr 1
  have h₁' : (m.1 : ℂ) = -(n.1 : ℂ) - 1 := by exact_mod_cast (show m.1 = -n.1-1 by omega)
  have h₂' : (m.2 : ℂ) = -(n.2 : ℂ) - 1 := by exact_mod_cast (show m.2 = -n.2-1 by omega)
  cases p <;> simp only [Equiv.symm_apply_apply, Bool.false_eq_true, ite_false, ite_true,
    referenceDensityTorusRawFourierPhase, referenceDensityShellMomentum,
    referenceDensityPhysicalModeMomentum, referenceDensityModeCoordinate, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul, Prod.fst_neg, Prod.snd_neg] <;> push_cast <;>
    rw [h₁', h₂'] <;> ring

/-- A translation-neutral corner pair has the derivative gain of the
diagonal probes, including when its signs agree and its momenta are opposite. -/
theorem nativeNeutralCornerPair_coord_pairedJetWord_norm_le
    (c L T : ℝ) [Fact (0 < T)] (a : ℂ) (n m : ℤ × ℤ)
    (hn : n ∈ irModes c L) (hm : m ∈ irModes c L)
    (hn₁ : n.1 = -1 ∨ n.1 = 0) (hn₂ : n.2 = -1 ∨ n.2 = 0)
    (hm₁ : m.1 = -1 ∨ m.1 = 0) (hm₂ : m.2 = -1 ∨ m.2 = 0)
    (v w : ℤˣ) (p q : Bool)
    {f j : ℕ} (β : Fin f → Bool × Bool) (dirs : Fin f → List (Fin 2))
    (U : VectorMeasure ((Fin f ⊕ Fin j) → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation] :
    let i := phiIdx (irEquiv c L (⟨n, hn⟩, v)) p
    let k := phiIdx (irEquiv c L (⟨m, hm⟩, w)) q
    let u : Finset (Fin (4*irDim c L)) := {i,k}
    i ≠ k →
    (∀ z, (∏ j ∈ u, nativeCenteredRetainedTranslation c L T z j) = 1) →
    L^2 * ‖(basis _).coord u (nativeSuccessorPairedJetWord c L T a β dirs U)‖ ≤
      2 * (L/T)^2 * ‖a‖⁻¹^2 * (Real.pi / T) ^ ordinaryJetOrder dirs * U.variation.real Set.univ := by
  classical
  intro i k u hik hNeutral
  have hT : 0 < T := Fact.out
  let X := nativeSuccessorPairedJetWord c L T a β dirs U
  change L^2 * ‖(basis _).coord u X‖ ≤ _
  by_cases hf : f = 2
  · subst f
    dsimp only [X]
    rw [coord_nativeSuccessorPairedJetWord,
      nativeSuccessorPairedJetCoord_eq_area_mul_pinned c L T a u β dirs U
        (fun y z => nativeOrdinaryLabelledRetainedRead_coord_translate_of_neutral c L T a u
          hNeutral 2 β _ y z)]
    let B (l : Fin 2) : ℝ := (T^2)⁻¹ * ‖a‖⁻¹ * (Real.pi / T) ^ (dirs l).length
    have hTest (y : (Fin 2 ⊕ Fin j) → ℝ × ℝ) :
        ‖nativeOrdinaryLabelledRetainedRead c L T a ((basis _).coord u) β
          (fun j => (dirs j).map ![(1,0),(0,1)]) (y ∘ Sum.inl)‖ ≤ 2 * (B 0 * B 1) := by
      unfold nativeOrdinaryLabelledRetainedRead
      rw [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_succ_apply,
        ExteriorAlgebra.ιMulti_zero_apply, mul_one]
      let x (l : Fin 2) := nativeOrdinaryOccurrenceJet c L T a (β l)
        ((dirs l).map ![(1,0),(0,1)]) (y (.inl l))
      change ‖(basis _).coord u (ExteriorAlgebra.ι ℂ (x 0) * ExteriorAlgebra.ι ℂ (x 1))‖ ≤ _
      have hi (l : Fin 2) : ‖x l i‖ ≤ B l :=
        nativeOrdinaryOccurrenceJet_cornerMode_norm_le c L T hT a (β l) (dirs l) _ n hn hn₁ hn₂ v p
      have hk (l : Fin 2) : ‖x l k‖ ≤ B l :=
        nativeOrdinaryOccurrenceJet_cornerMode_norm_le c L T hT a (β l) (dirs l) _ m hm hm₁ hm₂ w q
      rcases lt_or_gt_of_ne hik with h | h
      · have hp : (basis _).coord u (ExteriorAlgebra.ι ℂ (x 0) * ExteriorAlgebra.ι ℂ (x 1)) =
            x 0 i * x 1 k - x 0 k * x 1 i :=
          exteriorCoord_pair' (d := 2*irDim c L) (by omega) h (x 0) (x 1)
        rw [hp]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, norm_mul, two_mul]
        exact add_le_add (mul_le_mul_of_nonneg (hi 0) (hk 1) (norm_nonneg _) (by positivity))
          (mul_le_mul_of_nonneg (hk 0) (hi 1) (norm_nonneg _) (by positivity))
      · have hp : (basis _).coord {k, i} (ExteriorAlgebra.ι ℂ (x 0) * ExteriorAlgebra.ι ℂ (x 1)) =
            x 0 k * x 1 i - x 0 i * x 1 k :=
          exteriorCoord_pair' (d := 2*irDim c L) (by omega) h (x 0) (x 1)
        rw [show u = {k, i} from Finset.pair_comm _ _, hp]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, norm_mul, two_mul]
        exact add_le_add (mul_le_mul_of_nonneg (hk 0) (hi 1) (norm_nonneg _) (by positivity))
          (mul_le_mul_of_nonneg (hi 0) (hk 1) (norm_nonneg _) (by positivity))
    have hInt := VectorMeasure.norm_integral_le_of_norm_le_const (μ := U)
      (B := ContinuousLinearMap.mul ℝ ℂ) (Filter.Eventually.of_forall hTest)
    have hB : ‖ContinuousLinearMap.mul ℝ ℂ‖ ≤ 1 := ContinuousLinearMap.opNorm_mul_le ℝ ℂ
    have hOrd : ordinaryJetOrder dirs = (dirs 0).length + (dirs 1).length := by
      simp [ordinaryJetOrder, Fin.sum_univ_two]
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT]
    calc _ ≤ L^2 * (T^2 * (2 * (B 0 * B 1) * 1 * U.variation.real Set.univ)) := by
          gcongr
          refine hInt.trans ?_
          gcongr
      _ = _ := by
        simp only [B, hOrd, pow_add]
        field_simp [hT.ne']
  · rw [show (basis _).coord u X = 0 from nativeSuccessorPairedJetWord_coord_eq_zero_of_card_ne
      c L T a β dirs U (u := u) (by rw [show u = {i, k} from rfl, Finset.card_pair hik]; exact Ne.symm hf),
      norm_zero, mul_zero]
    positivity

/-- A translation-neutral corner pair reads a marked row with the power
of the ratio between the corner momentum and the engineering scale. -/
theorem nativeNeutralCornerPair_coord_pairedJetWord_enorm_le_mass
    (c L T : ℝ) [Fact (0 < T)] (a : ℂ) (n m : ℤ × ℤ)
    (hn : n ∈ irModes c L) (hm : m ∈ irModes c L)
    (hn₁ : n.1 = -1 ∨ n.1 = 0) (hn₂ : n.2 = -1 ∨ n.2 = 0)
    (hm₁ : m.1 = -1 ∨ m.1 = 0) (hm₂ : m.2 = -1 ∨ m.2 = 0)
    (v w : ℤˣ) (p q : Bool)
    {f : ℕ} (β : Fin f → Bool × Bool) (dirs : Fin f → List (Fin 2))
    (U : VectorMeasure ((Fin f ⊕ Fin 1) → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation]
    (Tm κ ρ s r η : ℝ) [Fact (0 < r*Tm)] (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (hs : 0 < s) (hπ : Real.pi / T ≤ η*s) :
    let i := phiIdx (irEquiv c L (⟨n, hn⟩, v)) p
    let k := phiIdx (irEquiv c L (⟨m, hm⟩, w)) q
    let u : Finset (Fin (4*irDim c L)) := {i,k}
    i ≠ k →
    (∀ z, (∏ j ∈ u, nativeCenteredRetainedTranslation c L T z j) = 1) →
    ‖(L : ℂ)^2 * (basis _).coord u (nativeSuccessorPairedJetWord c L T a β dirs U)‖ₑ ≤
      ENNReal.ofReal (2 * (L/T)^2 * ‖a‖⁻¹^2 / ρ^2 * η^ordinaryJetOrder dirs) *
        nativeJetMass Tm κ ρ s r dirs U := by
  intro i k u hik hNeutral
  have hT : 0 < T := Fact.out
  by_cases hf : f = 2
  · subst f
    let K := 2 * (L/T)^2 * ‖a‖⁻¹^2
    let o := ordinaryJetOrder dirs
    have hP : ρ^2 * (Real.sqrt s)^2 * s^(o + 1) / s^2 = ρ^2 * s^o := by
      rw [Real.sq_sqrt hs.le]
      field_simp
      ring
    have hW : U.variation Set.univ ≤
        ∫⁻ y, referenceUV_torusSteinerWeight (r*Tm) κ (fun i => r • y i) ∂U.variation := by
      rw [← lintegral_one]
      exact lintegral_mono fun _ => referenceUV_torusSteinerWeight_one_le _ _ hκ _
    have hη : 0 ≤ η := nonneg_of_mul_nonneg_left ((by positivity : 0 ≤ Real.pi / T).trans hπ) hs
    have hpow : (Real.pi / T)^o ≤ η^o * s^o := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hπ _
    have hNorm := nativeNeutralCornerPair_coord_pairedJetWord_norm_le c L T a n m hn hm
      hn₁ hn₂ hm₁ hm₂ v w p q β dirs U hik hNeutral
    have hRead := norm_pow (L : ℂ) 2
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs] at hRead
    unfold nativeJetMass
    change _ ≤ ENNReal.ofReal (K / ρ^2 * η^o) *
      (ENNReal.ofReal (ρ^2 * (Real.sqrt s)^2 * s^(o + 1) / s^2) * _)
    rw [hP, ← ofReal_norm, norm_mul, hRead]
    refine le_trans (ENNReal.ofReal_le_ofReal hNorm) ?_
    change ENNReal.ofReal (K * (Real.pi / T)^o * U.variation.real Set.univ) ≤ _
    calc
      _ ≤ ENNReal.ofReal ((K / ρ^2 * η^o) * (ρ^2 * s^o) * U.variation.real Set.univ) := by
        apply ENNReal.ofReal_le_ofReal
        have hc : K / ρ^2 * η^o * (ρ^2 * s^o) = K * (η^o * s^o) := by
          field_simp
        rw [hc]
        gcongr
      _ = ENNReal.ofReal (K / ρ^2 * η^o) *
          (ENNReal.ofReal (ρ^2 * s^o) * U.variation Set.univ) := by
        rw [ENNReal.ofReal_mul (by dsimp [K]; positivity), ENNReal.ofReal_mul (by positivity),
          measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _), mul_assoc]
      _ ≤ _ := by gcongr
  · have hzero := nativeSuccessorPairedJetWord_coord_eq_zero_of_card_ne c L T a β dirs U
      (u := u) (by rw [show u = {i,k} from rfl, Finset.card_pair hik]; exact Ne.symm hf)
    rw [hzero, mul_zero, enorm_zero]
    exact zero_le

/-- The coincidence atom is read by the signed two-field determinant.
The formula accepts opposite retained modes of a same-sign label. -/
theorem nativeNeutralPair_contactAtom_coord
    (c L T : ℝ) [Fact (0 < T)] (a : ℂ) (i k : Fin (4*irDim c L)) (hik : i ≠ k)
    (hNeutral : ∀ z, (∏ j ∈ ({i,k} : Finset (Fin (4*irDim c L))),
      nativeCenteredRetainedTranslation c L T z j) = 1)
    (β : Fin 2 → Bool × Bool) (α : ℂ) :
    let x := nativeOrdinaryOccurrenceJet c L T a (β 0) [] 0
    let y := nativeOrdinaryOccurrenceJet c L T a (β 1) [] 0
    (if i < k then (1 : ℂ) else -1) *
      (basis _).coord {i,k} (nativeSuccessorPairedJetWord c L T a β (fun _ => [])
        (VectorMeasure.dirac (0 : (Fin 2 ⊕ Fin 1) → ℝ × ℝ) α)) =
      (T : ℂ)^2 * ((x i * y k - x k * y i) * α) := by
  intro x y
  rw [nativePositionContactAtom_coord c L T a _ hNeutral]
  unfold nativeOrdinaryLabelledRetainedRead
  rw [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_succ_apply,
    ExteriorAlgebra.ιMulti_zero_apply, mul_one]
  change (if i < k then (1 : ℂ) else -1) *
    ((T : ℂ)^2 * ((basis _).coord {i,k} (ExteriorAlgebra.ι ℂ x * ExteriorAlgebra.ι ℂ y) * α)) = _
  have hCoord {b d : Fin (4 * irDim c L)} (h : b < d) :
      (basis _).coord {b,d} (ExteriorAlgebra.ι ℂ x * ExteriorAlgebra.ι ℂ y) =
        x b * y d - x d * y b :=
    exteriorCoord_pair' (d := 2*irDim c L) (by omega) h x y
  rcases lt_or_gt_of_ne hik with h | h
  · rw [ite_eq_left h, one_mul, hCoord h]
  · rw [ite_eq_right h.not_gt, Finset.pair_comm, hCoord h]
    ring

private theorem nativeOccurrenceZero_matchesColor
    (c L T : ℝ) (a : ℂ) (n : ℤ × ℤ) (hn : n ∈ irModes c L) (w : ℤˣ)
    (p : Bool) (β : Bool × Bool) :
    nativeOrdinaryOccurrenceJet c L T a β [] 0 (phiIdx (irEquiv c L (⟨n, hn⟩, w)) p) =
      if β = (decide (w = 1), !p) then
        (if p then (1 : ℂ) else -1) * (((T : ℂ)^2)⁻¹ * a⁻¹)
      else 0 := by
  rw [occurrenceJet_nil_zero_apply]
  obtain ⟨b, q⟩ := β
  cases p <;> cases q <;> simp [eq_comm]

/-- The opposite-mode same-sign probe selects the matching ordered pair
with the exterior permutation sign. A different unordered colour pair
makes both terms zero. -/
theorem nativeSameSignPair_contactAtom_coord
    (c L T : ℝ) [Fact (0 < T)] (a : ℂ) (ha : a ≠ 0)
    (n m : ℤ × ℤ) (hn : n ∈ irModes c L) (hm : m ∈ irModes c L)
    (h₁ : n.1 + m.1 = -1) (h₂ : n.2 + m.2 = -1)
    (v w : ℤˣ) (hvw : v ≠ w) (p : Bool) (β : Fin 2 → Bool × Bool) (α : ℂ) :
    let i := phiIdx (irEquiv c L (⟨n, hn⟩, v)) p
    let k := phiIdx (irEquiv c L (⟨m, hm⟩, w)) p
    let b := (decide (v = 1), !p)
    let d := (decide (w = 1), !p)
    (if i < k then (1 : ℂ) else -1) *
      (basis _).coord {i,k} (nativeSuccessorPairedJetWord c L T a β (fun _ => [])
        (VectorMeasure.dirac (0 : (Fin 2 ⊕ Fin 1) → ℝ × ℝ) α)) =
      (if β 0 = b ∧ β 1 = d then 1 else 0) * (α * (a⁻¹^2 / (T : ℂ)^2)) -
        (if β 1 = b ∧ β 0 = d then 1 else 0) * (α * (a⁻¹^2 / (T : ℂ)^2)) := by
  intro i k b d
  have hik : i ≠ k := by
    intro h
    exact hvw (congrArg Prod.snd ((irEquiv c L).injective (phiIdx_inj.mp h).1))
  have hNeutral := sameSignOppositeModePair_neutral c L T n m hn hm h₁ h₂ v w p hik
  rw [nativeNeutralPair_contactAtom_coord c L T a i k hik hNeutral]
  dsimp only [i, k]
  simp only [nativeOccurrenceZero_matchesColor]
  change (T : ℂ)^2 * ((_ - _) * α) = _
  let F := ((T : ℂ)^2)⁻¹ * a⁻¹
  have he (r s : Fin 2) :
      (if β r = b then (if p then (1 : ℂ) else -1)*F else 0) *
        (if β s = d then (if p then (1 : ℂ) else -1)*F else 0) =
      if β r = b ∧ β s = d then F^2 else 0 := by
    by_cases hr : β r = b <;> by_cases hs : β s = d <;> cases p <;>
      simp [hr, hs, pow_two]
  rw [he, mul_comm (if β 0 = d then (if p then (1 : ℂ) else -1)*F else 0), he]
  have hT : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Fact.out : 0 < T).ne'
  dsimp only [F]
  split_ifs <;> field_simp [hT, ha] <;> ring

/-- Summing the corner probes of irrelevant marked rows keeps one power
of the relative corner momentum. -/
theorem nativeNeutralCornerPair_hasSum_enorm_le_irrelevantMass
    (c L T : ℝ) [Fact (0 < T)] (a : ℂ) (n m : ℤ × ℤ)
    (hn : n ∈ irModes c L) (hm : m ∈ irModes c L)
    (hn₁ : n.1 = -1 ∨ n.1 = 0) (hn₂ : n.2 = -1 ∨ n.2 = 0)
    (hm₁ : m.1 = -1 ∨ m.1 = 0) (hm₂ : m.2 = -1 ∨ m.2 = 0)
    (v w : ℤˣ) (p q : Bool)
    {I : Type*} (f : I → ℕ) (β : ∀ l, Fin (f l) → Bool × Bool)
    (dirs : ∀ l, Fin (f l) → List (Fin 2))
    (U : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin 1) → ℝ × ℝ) ℂ) [∀ l, IsFiniteMeasure (U l).variation]
    (Tm κ ρ s r η : ℝ) [Fact (0 < r*Tm)] (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (hs : 0 < s) (hη : η ≤ 1) (hπ : Real.pi / T ≤ η*s)
    (hIrr : ∀ l, 3 ≤ f l / 2 + (ordinaryJetOrder (dirs l) + 1)) {z : ℂ} :
    let i := phiIdx (irEquiv c L (⟨n, hn⟩, v)) p
    let k := phiIdx (irEquiv c L (⟨m, hm⟩, w)) q
    let u : Finset (Fin (4*irDim c L)) := {i,k}
    i ≠ k →
    (∀ y, (∏ j ∈ u, nativeCenteredRetainedTranslation c L T y j) = 1) →
    HasSum (fun l => (L : ℂ)^2 *
      (basis _).coord u (nativeSuccessorPairedJetWord c L T a (β l) (dirs l) (U l))) z →
    ‖z‖ₑ ≤ ENNReal.ofReal (2 * (L/T)^2 * ‖a‖⁻¹^2 / ρ^2 * η) *
      nativeJetFamilyMass f Tm κ ρ s r dirs U := by
  intro i k u hik hNeutral h
  have hT : 0 < T := Fact.out
  have hη₀ : 0 ≤ η := nonneg_of_mul_nonneg_left ((by positivity : 0 ≤ Real.pi / T).trans hπ) hs
  rw [← h.tsum_eq]
  refine enorm_tsum_le_tsum_enorm.trans ?_
  unfold nativeJetFamilyMass
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro l
  by_cases hf : f l = 2
  · have ho : 1 ≤ ordinaryJetOrder (dirs l) := by have := hIrr l; omega
    refine (nativeNeutralCornerPair_coord_pairedJetWord_enorm_le_mass c L T a n m hn hm
      hn₁ hn₂ hm₁ hm₂ v w p q (β l) (dirs l) (U l) Tm κ ρ s r η hκ hρ hs hπ hik hNeutral).trans ?_
    apply mul_le_mul' _ le_rfl
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa only [pow_one] using pow_le_pow_of_le_one hη₀ hη ho
  · have hzero := nativeSuccessorPairedJetWord_coord_eq_zero_of_card_ne c L T a
      (β l) (dirs l) (U l) (u := u)
      (by rw [show u = {i,k} from rfl, Finset.card_pair hik]; exact Ne.symm hf)
    rw [hzero, mul_zero, enorm_zero]
    exact zero_le

/-- In a charge-invariant transfer, a same-sign contact is the negative
of the sum of the other rows at its opposite-mode probe, in the
normalization of the diagonal contact readback. -/
theorem nativeSameSignContactAmplitude_of_charge_and_transferReads
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * (packet7InitialRadius D / 2 * L))]
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I) (U : NativePositionWords labels)
    (a : ℂ) (ha : a ≠ 0) (v w : ℤˣ) (hvw : v ≠ w) (p : Bool)
    (n m : ℤ × ℤ) (hn : n ∈ irModes (packet7InitialRadius D) L)
    (hm : m ∈ irModes (packet7InitialRadius D) L)
    (h₁ : n.1 + m.1 = -1) (h₂ : n.2 + m.2 = -1) :
    let c := packet7InitialRadius D
    let T := c/2*L
    let new := nativePositionShellWordLabels labels nativePositionLocalWordLabels
    let rows := nativePositionShellRowsT_withContacts labels D g j L U
    let word (l : NativePositionShellLabel labels (C := NativePositionLocalLabel) 1) :=
      nativeSuccessorPairedJetWord c L T a (new.colors 1 l) (new.directions 1 l) (rows 1 l)
    let β : NativePositionLocalLabel 1 := ![(decide (v = 1), !p), (decide (w = 1), !p)]
    let α := nativePositionShellTaylorContacts labels (nativePositionShellGeometryT D g j L)
      (nativePositionTrimGeometryT T ((2 : ℝ)^j)⁻¹ (inv_pos.mpr (pow_pos zero_lt_two _)))
      (nativeDivisor D g j) (nativeDivisor D g (j+1)) U 1 β
    let Q := nativeReceivingLowModeProjection c L (j+1)
    ∀ x : Alg (irDim c L), let Y := nativeReceivingTransfer D g L j x
    nativeChargeMap c L Y = Y →
    planeNorm (adaptedMode L n) ≤ c / 2^(j+1) → planeNorm (adaptedMode L m) ≤ c / 2^(j+1) →
    (∀ read : Alg (irDim c L) →ₗ[ℂ] ℂ, (∀ Z, read (Q Z) = read Z) →
      HasSum (fun l => read (word l)) (read (Q Y))) →
    let e := irEquiv c L (⟨n, hn⟩, v)
    let f := irEquiv c L (⟨m, hm⟩, w)
    let i := phiIdx e p
    let k := phiIdx f p
    let read := ((L : ℂ)^2 * (if i < k then 1 else -1)) • (basis _).coord {i,k}
    HasSum (fun l : {l : NativePositionShellLabel labels (C := NativePositionLocalLabel) 1 //
      l ≠ .contact β} => read (word l.val))
      (-(α * (a⁻¹^2 * ((L : ℂ)/T)^2))) := by
  classical
  intro c T new rows word β α Q x Y hY hν hμ hrep e f i k read
  have he : e ∈ lowShellModes c L (j+1) := by simpa [e, lowShellModes] using hν
  have hf : f ∈ lowShellModes c L (j+1) := by simpa [f, lowShellModes] using hμ
  have hmask (Z : Alg (irDim c L)) : read (Q Z) = read Z := by
    simp only [read, Q, LinearMap.smul_apply, smul_eq_mul, nativeReceivingLowModeProjection_eq,
      Module.Basis.coord_apply, repr_torus]
    rw [Finset.prod_eq_one, one_mul]
    intro l hl
    rcases Finset.mem_insert.mp hl with rfl | hl
    · rw [show i = phiIdx e p from rfl, blockMode_phi, ite_eq_left he]
    · rw [Finset.mem_singleton.mp hl, show k = phiIdx f p from rfl, blockMode_phi, ite_eq_left hf]
  have hzero : read Y = 0 := by
    simp only [read, LinearMap.smul_apply, smul_eq_mul, Module.Basis.coord_apply]
    rw [repr_sameSignMixedPair_eq_zero_of_nativeChargeMap_eq hY (⟨n, hn⟩, v) (⟨m, hm⟩, w) hvw p,
      mul_zero]
  have hatom : word (.contact β) = nativeSuccessorPairedJetWord c L T a β (fun _ => [])
      (VectorMeasure.dirac (0 : (Fin 2 ⊕ Fin 1) → ℝ × ℝ) α) := by
    change nativeSuccessorPairedJetWord c L T a β (fun _ => [])
      (VectorMeasure.dirac (0 : (Fin 2 ⊕ Fin 1) → ℝ × ℝ)
        (α - nativePositionKineticContacts D g (j+1) 1 β)) = _
    rw [show nativePositionKineticContacts D g (j+1) 1 β = 0 from rfl, sub_zero]
  have hβ : decide (v = 1) ≠ decide (w = 1) := by
    rcases Int.units_eq_one_or v with rfl | rfl <;> rcases Int.units_eq_one_or w with rfl | rfl <;>
      first | exact (hvw rfl).elim | decide
  have hA := nativeSameSignPair_contactAtom_coord c L T a ha n m hn hm h₁ h₂ v w hvw p β α
  have hA' : (if i < k then (1 : ℂ) else -1) *
      (basis _).coord {i,k} (word (.contact β)) = α * (a⁻¹^2 / (T : ℂ)^2) := by
    rw [hatom]
    simpa [β, hβ, Ne.symm hβ] using hA
  have hread : read (word (.contact β)) = α * (a⁻¹^2 * ((L : ℂ)/T)^2) := by
    simp only [read, LinearMap.smul_apply, smul_eq_mul, mul_assoc]
    rw [hA', div_pow, div_eq_mul_inv, div_eq_mul_inv]
    ring
  have hs := hasSum_subtype_ne (hrep read hmask) (.contact β)
  simpa only [hmask, hzero, hread, zero_sub] using hs

/-- Every marked contact with a repeated or reversed ordered colour
pair has zero amplitude, including contributions from Wick histories. -/
theorem nativePositionContactAmplitude_marked_eq_zero_of_not_strict
    {f : ℕ} {dirs : Fin f → List (Fin 2)}
    (trim : NativePositionTrim f (1 : Fin 2).val dirs) (geometry : NativePositionTrimGeometry)
    (β : Fin f → Bool × Bool) (ζ : ℂ)
    (U : VectorMeasure ((Fin f ⊕ Fin (1 : Fin 2).val) → ℝ × ℝ) ℂ)
    (l : NativePositionLocalLabel 1)
    (hl : ¬ nativePositionLocalColorIndex (l 0) < nativePositionLocalColorIndex (l 1)) :
    nativePositionContactAmplitude trim geometry β ζ U l = 0 := by
  classical
  by_cases hf : f = 2
  · subst f
    have hguard : nativePositionLocalColorIndex (l 1) < nativePositionLocalColorIndex (l 0) ∨
        l 0 = l 1 := by
      rcases lt_or_eq_of_le (le_of_not_gt hl) with h | h
      · exact Or.inl h
      · exact Or.inr (nativePositionLocalColorIndex_injective h.symm)
    unfold nativePositionContactAmplitude
    dsimp only
    split_ifs with h h₂
    · rw [List.sum_eq_zero, mul_zero]
      intro x hx
      obtain ⟨⟨d,b⟩, -, rfl⟩ := List.mem_map.mp hx
      change nativePositionQuadraticContactSign β l d (fun _ => []) * b = 0
      rcases hguard with hlt | he
      · simp only [nativePositionQuadraticContactSign, hlt, true_or, ite_true, zero_mul]
      · simp [nativePositionQuadraticContactSign, he]
    all_goals first | rfl | omega
  · unfold nativePositionContactAmplitude
    dsimp only
    exact dif_neg hf

/-- Only the six strictly ordered colour pairs can occur among the
marked bare quadratic contacts of a native shell. -/
theorem nativePositionShellTaylorContacts_marked_eq_zero_of_not_strict
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (geometry : NativePositionShellGeometry) (trimGeometry : NativePositionTrimGeometry)
    (d ζ : ℂ) (U : NativePositionWords labels) (l : NativePositionLocalLabel 1)
    (hl : ¬ nativePositionLocalColorIndex (l 0) < nativePositionLocalColorIndex (l 1)) :
    nativePositionShellTaylorContacts labels geometry trimGeometry d ζ U 1 l = 0 := by
  simp only [nativePositionShellTaylorContacts,
    nativePositionContactAmplitude_marked_eq_zero_of_not_strict _ _ _ _ _ _ hl, tsum_zero, add_zero]

end TiltedIsing.Impl.Reference.Packet7R1

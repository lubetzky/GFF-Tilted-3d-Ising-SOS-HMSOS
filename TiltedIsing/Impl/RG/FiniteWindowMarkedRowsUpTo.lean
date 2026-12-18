-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowMarkedSectorSeed
public import TiltedIsing.Impl.RG.FiniteWindowMarkedOccurrenceEnvelope
import TiltedIsing.Impl.RG.FiniteWindowMarkedActivityReserve

/-! # A common price and cutoff tail for finitely many ordered source sectors -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- At any fixed depth, including the seed, the three prepared word
tables have one price before the physical period and the UV cutoff.
The word prices are at the stronger spatial weight, with a reserve
for the period comparison. -/
@[expose] noncomputable def P267MarkedRowsUpTo
    (D : AdaptedInfraredCutoffData) (g κ κ' ρ B : ℝ) (j cap : ℕ)
    (a : Fin 3 → Bool → ℂ) : Prop :=
  let R := ((2 : ℝ)^j)⁻¹
  let T (L : ℝ) := packet7InitialRadius D/2*L
  let active (p : PlaneInputIndex) := Even p.1 ∧ 0 < p.1 ∧ p.2.1 ≤ cap
  0 < κ ∧ κ < κ' ∧ 0 < ρ ∧ 0 < B ∧
  ∃ (δ : ℝ) (M : PlaneInputIndex → ℝ≥0∞)
    (U : Window → SelectedPlaneWords) (V : ℝ → SelectedPlaneWords) (Y : SelectedPlaneWords),
    0 < δ ∧ (∀ p, M p < ⊤) ∧ (∑' p, packet9MarkedEnvelopeActivity cap ρ δ j M p) < ⊤ ∧
    ENNReal.ofReal B * (∑' p, packet9MarkedEnvelopeActivity cap ρ δ j M p) < 1 ∧
    (∀ p, active p →
      (∫⁻ x, referencePlanar_steinerWeight κ' (R • x)
        ∂(Y p.1 p.2.1 p.2.2.1 p.2.2.2).variation) ≤ M p) ∧
    (∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
      letI : Fact (0 < R*T L) := ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _))
        (mul_pos (packet7InitialRadius_half_pos D) hL)⟩
      (∀ p, active p → torusReceivingWordMass (T L) κ' j (V L) p ≤ M p) ∧
      (∀ᶠ N : ℕ in atTop,
        (∀ p, active p → torusReceivingWordMass (T L) κ' j (U ⟨D,L,hL,N⟩) p ≤ M p) ∧
        P267FlatPreparedJetsUpTo ⟨D,L,hL,N⟩ g j cap (U ⟨D,L,hL,N⟩) a) ∧
      ∀ p, active p → Tendsto (fun N => VectorMeasure.etvDist
        (U ⟨D,L,hL,N⟩ p.1 p.2.1 p.2.2.1 p.2.2.2) (V L p.1 p.2.1 p.2.2.1 p.2.2.2))
        atTop (𝓝 0)) ∧
    ∀ p, active p → Tendsto (fun L : ℝ =>
      if hL : 0 < L then
        letI : Fact (0 < R*T L) := ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _))
          (mul_pos (packet7InitialRadius_half_pos D) hL)⟩
        torusReceivingWordMass (T L) κ j
          (fun f m β col => V L f m β col - Y f m β col) p
      else 0) atTop (𝓝 0)

/-- Assemble the finitely many tables on their original dependent word indices. -/
@[expose] noncomputable def packet9MarkedWordsFromSectors {cap : ℕ}
    (V : ∀ m : Fin (cap + 1), ∀ q : SectorWord m.val, VM q.1 m.val) : SelectedPlaneWords :=
  fun f m β col => if h : m < cap + 1 then V ⟨m,h⟩ ⟨f,β,col⟩ else 0

/-- At a fixed depth, the sector tables on their common receiving
labels have one variation price and one cutoff tail. The ordinary sector
provides the strict margin, after which a positive source weight can be
chosen for the positive marked sectors. -/
theorem P267MarkedRowsUpTo.of_sectorTables
    (D : AdaptedInfraredCutoffData) (g κ κ' ρ B : ℝ) (j cap : ℕ) (a : Fin 3 → Bool → ℂ)
    (hκ : 0 < κ) (hκ' : κ < κ') (hρ : 0 < ρ) (hB : 0 < B)
    (M : Fin (cap + 1) → PlaneInputIndex → ℝ≥0∞) (hM : ∀ m p, M m p < ⊤)
    (hFull : ∀ m, (∑' p, packet9MarkedEnvelopeActivity cap ρ 1 j (M m) p) < ⊤)
    (budget : ℝ≥0∞) (hCap : budget < ⊤) (hSmall : ENNReal.ofReal B * budget < 1)
    (hOrd : (∑' p, packet9MarkedEnvelopeActivity cap ρ 0 j (M 0) p) < budget)
    (U : Window → ∀ m : Fin (cap + 1), ∀ q : SectorWord m.val, VM q.1 m.val)
    (V : ℝ → ∀ m : Fin (cap + 1), ∀ q : SectorWord m.val, VM q.1 m.val)
    (Y : ∀ m : Fin (cap + 1), ∀ q : SectorWord m.val, VM q.1 m.val) :
    let R := ((2 : ℝ)^j)⁻¹
    let T (L : ℝ) := packet7InitialRadius D/2*L
    let tag (m : Fin (cap + 1)) (q : SectorWord m.val) : PlaneInputIndex := ⟨q.1,m.val,q.2⟩
    let mass (η L : ℝ) (hL : 0 < L) {f m : ℕ} (ν : VM f m) :=
      letI : Fact (0 < R*T L) := ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _))
        (mul_pos (packet7InitialRadius_half_pos D) hL)⟩
      ∫⁻ x, referenceUV_torusSteinerWeight (R*T L) η (R • x) ∂ν.variation
    (∀ m q, Even q.1 → 0 < q.1 →
      (∫⁻ x, referencePlanar_steinerWeight κ' (R • x) ∂(Y m q).variation) ≤ M m (tag m q)) →
    (∀ m, ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
      (∀ q, Even q.1 → 0 < q.1 → mass κ' L hL (V L m q) ≤ M m (tag m q)) ∧
      (∀ᶠ N : ℕ in atTop, ∀ q, Even q.1 → 0 < q.1 →
        mass κ' L hL (U ⟨D,L,hL,N⟩ m q) ≤ M m (tag m q)) ∧
      ∀ q, Even q.1 → 0 < q.1 → Tendsto (fun N => VectorMeasure.etvDist
        (U ⟨D,L,hL,N⟩ m q) (V L m q)) atTop (𝓝 0)) →
    (∀ m q, Even q.1 → 0 < q.1 → Tendsto (fun L : ℝ =>
      if hL : 0 < L then mass κ L hL (V L m q - Y m q) else 0) atTop (𝓝 0)) →
    (∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N : ℕ in atTop,
      P267FlatPreparedJetsUpTo ⟨D,L,hL,N⟩ g j cap
        (packet9MarkedWordsFromSectors (U ⟨D,L,hL,N⟩)) a) →
    P267MarkedRowsUpTo D g κ κ' ρ B j cap a := by
  classical
  intro R T tag mass hPlane hPhysical hPeriod hRead
  let P (p : PlaneInputIndex) := if h : p.2.1 < cap + 1 then M ⟨p.2.1,h⟩ p else 0
  have hP (p : PlaneInputIndex) : P p < ⊤ := by
    by_cases hp : p.2.1 < cap + 1
    · simpa only [P,dite_eq_left hp] using hM ⟨p.2.1,hp⟩ p
    · simpa only [P,dite_eq_right hp] using ENNReal.zero_lt_top
  have hActivity (p : PlaneInputIndex) :
      packet9MarkedEnvelopeActivity cap ρ 1 j P p ≤
        ∑ k : Fin (cap + 1), packet9MarkedEnvelopeActivity cap ρ 1 j (M k) p := by
    obtain ⟨f,m,β,col⟩ := p
    by_cases hm : m < cap + 1
    · let k : Fin (cap + 1) := ⟨m,hm⟩
      have hEq : packet9MarkedEnvelopeActivity cap ρ 1 j P ⟨f,m,β,col⟩ =
          packet9MarkedEnvelopeActivity cap ρ 1 j (M k) ⟨f,m,β,col⟩ := by
        simp only [packet9MarkedEnvelopeActivity,P,dite_eq_left hm,k]
      rw [hEq]
      exact Finset.single_le_sum
        (f := fun l : Fin (cap + 1) => packet9MarkedEnvelopeActivity cap ρ 1 j (M l) ⟨f,m,β,col⟩)
        (fun _ _ => zero_le) (Finset.mem_univ k)
    · have hm' : ¬ m ≤ cap := by omega
      simp [packet9MarkedEnvelopeActivity,hm']
  have hF : (∑' p, packet9MarkedEnvelopeActivity cap ρ 1 j P p) < ⊤ := by
    refine (ENNReal.tsum_le_tsum hActivity).trans_lt ?_
    let F (p : PlaneInputIndex) (k : Fin (cap+1)) :=
      packet9MarkedEnvelopeActivity cap ρ 1 j (M k) p
    change (∑' p, ∑ k, F p k) < ⊤
    have hSum : (∑' p, ∑ k, F p k) = ∑' p, ∑' k, F p k := by
      simp only [tsum_fintype]
    rw [hSum, ENNReal.tsum_comm, tsum_fintype]
    exact ENNReal.sum_lt_top.mpr fun k _ => hFull k
  have hO : (∑' p, packet9MarkedEnvelopeActivity cap ρ 0 j P p) < budget := by
    refine (ENNReal.tsum_le_tsum (fun p => ?_)).trans_lt hOrd
    obtain ⟨f,m,β,col⟩ := p
    cases m <;> simp [P,packet9MarkedEnvelopeActivity,zero_pow (Nat.succ_ne_zero _)]
  obtain ⟨δ,hδ,_,hδPrice⟩ := packet9MarkedEnvelopeActivity_exists_small
    cap j ρ hρ.le P budget hO hF
  refine ⟨hκ,hκ',hρ,hB,δ,P,fun w => packet9MarkedWordsFromSectors (U w),
    fun L => packet9MarkedWordsFromSectors (V L),packet9MarkedWordsFromSectors Y,
    hδ,hP,hδPrice.trans hCap,(mul_le_mul' le_rfl hδPrice.le).trans_lt hSmall,?_,?_,?_⟩
  · rintro ⟨f,m,β,col⟩ ⟨he,hf,hm⟩
    have hm' : m < cap + 1 := Nat.lt_succ_of_le hm
    simpa only [P,tag,packet9MarkedWordsFromSectors,dite_eq_left hm'] using
      hPlane ⟨m,hm'⟩ ⟨f,β,col⟩ he hf
  · filter_upwards [eventually_all.mpr hPhysical,hRead] with L hL hR
    intro hpos
    have hUniform := eventually_all.mpr fun m : Fin (cap + 1) => (hL m hpos).2.1
    refine ⟨?_,?_,?_⟩
    · rintro ⟨f,m,β,col⟩ ⟨he,hf,hm⟩
      have hm' : m < cap + 1 := Nat.lt_succ_of_le hm
      simpa only [torusReceivingWordMass,mass,tag,P,packet9MarkedWordsFromSectors,dite_eq_left hm'] using
        (hL ⟨m,hm'⟩ hpos).1 ⟨f,β,col⟩ he hf
    · filter_upwards [hUniform,hR hpos] with N hN hS
      refine ⟨?_,hS⟩
      rintro ⟨f,m,β,col⟩ ⟨he,hf,hm⟩
      have hm' : m < cap + 1 := Nat.lt_succ_of_le hm
      simpa only [torusReceivingWordMass,mass,tag,P,packet9MarkedWordsFromSectors,dite_eq_left hm'] using
        hN ⟨m,hm'⟩ ⟨f,β,col⟩ he hf
    · rintro ⟨f,m,β,col⟩ ⟨he,hf,hm⟩
      have hm' : m < cap + 1 := Nat.lt_succ_of_le hm
      simpa only [packet9MarkedWordsFromSectors,dite_eq_left hm'] using
        (hL ⟨m,hm'⟩ hpos).2.2 ⟨f,β,col⟩ he hf
  · rintro ⟨f,m,β,col⟩ ⟨he,hf,hm⟩
    have hm' : m < cap + 1 := Nat.lt_succ_of_le hm
    simpa only [torusReceivingWordMass,mass,packet9MarkedWordsFromSectors,dite_eq_left hm'] using
      hPeriod ⟨m,hm'⟩ ⟨f,β,col⟩ he hf

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

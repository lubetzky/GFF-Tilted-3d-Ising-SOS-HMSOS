-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowMarkedRowsAt
import TiltedIsing.Impl.RG.SelectedFiniteWindowMarkedSuccessorIterated

/-! # Joining the three ordered receiving sectors -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- A table assembled from the ordinary sector and the two ordered marked
sectors. The other sectors are outside the receiving word invariant. -/
@[expose] noncomputable def finiteWindowWordsFromSectors
    (V : ∀ m : Fin 3, ∀ q : SectorWord m.val, VM q.1 m.val) : SelectedPlaneWords :=
  fun f m β col => if h : m < 3 then V ⟨m,h⟩ ⟨f,β,col⟩ else 0

/-- At a fixed depth, the three sector tables on their common receiving
labels have one variation price and one cutoff tail. The ordinary sector
provides the strict margin, after which a positive source weight can be
chosen for the two marked sectors. -/
theorem P267MarkedRowsAt.of_sectorTables
    (D : AdaptedInfraredCutoffData) (g κ κ' ρ B : ℝ) (j : ℕ) (a : Fin 3 → Bool → ℂ)
    (hκ : 0 < κ) (hκ' : κ < κ') (hρ : 0 < ρ) (hB : 0 < B)
    (M : Fin 3 → PlaneInputIndex → ℝ≥0∞) (hM : ∀ m p, M m p < ⊤)
    (hFull : ∀ m, (∑' p, envelopeActivity ρ 1 j (M m) p) < ⊤)
    (cap : ℝ≥0∞) (hCap : cap < ⊤) (hSmall : ENNReal.ofReal B * cap < 1)
    (hOrd : (∑' p, envelopeActivity ρ 0 j (M 0) p) < cap)
    (U : Window → ∀ m : Fin 3, ∀ q : SectorWord m.val, VM q.1 m.val)
    (V : ℝ → ∀ m : Fin 3, ∀ q : SectorWord m.val, VM q.1 m.val)
    (Y : ∀ m : Fin 3, ∀ q : SectorWord m.val, VM q.1 m.val) :
    let R := ((2 : ℝ)^j)⁻¹
    let T (L : ℝ) := packet7InitialRadius D/2*L
    let tag (m : Fin 3) (q : SectorWord m.val) : PlaneInputIndex := ⟨q.1,m.val,q.2⟩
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
      P267ConservingSectorJetsAt ⟨D,L,hL,N⟩ g j
        (finiteWindowWordsFromSectors (U ⟨D,L,hL,N⟩)) a) →
    P267MarkedRowsAt D g κ κ' ρ B j a := by
  classical
  intro R T tag mass hPlane hPhysical hPeriod hRead
  let P (p : PlaneInputIndex) := if h : p.2.1 < 3 then M ⟨p.2.1,h⟩ p else 0
  have hP (p : PlaneInputIndex) : P p < ⊤ := by
    by_cases hp : p.2.1 < 3
    · simpa only [P,dite_eq_left hp] using hM ⟨p.2.1,hp⟩ p
    · simpa only [P,dite_eq_right hp] using ENNReal.zero_lt_top
  have hActivity (p : PlaneInputIndex) :
      envelopeActivity ρ 1 j P p ≤
        (envelopeActivity ρ 1 j (M 0) p + envelopeActivity ρ 1 j (M 1) p) +
        envelopeActivity ρ 1 j (M 2) p := by
    obtain ⟨f,m,β,col⟩ := p
    by_cases hm : m < 3
    · let k : Fin 3 := ⟨m,hm⟩
      have hEq : envelopeActivity ρ 1 j P ⟨f,m,β,col⟩ =
          envelopeActivity ρ 1 j (M k) ⟨f,m,β,col⟩ := by
        simp only [envelopeActivity,P,dite_eq_left hm,k]
      rw [hEq]
      let F (l : Fin 3) := envelopeActivity ρ 1 j (M l) ⟨f,m,β,col⟩
      have hSum : F k ≤ ∑ l, F l :=
        Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ k)
      simpa only [Fin.sum_univ_three, F, add_assoc] using hSum
    · have hm' : ¬ m ≤ 2 := by omega
      simp [envelopeActivity,hm']
  have hF : (∑' p, envelopeActivity ρ 1 j P p) < ⊤ := by
    refine (ENNReal.tsum_le_tsum hActivity).trans_lt ?_
    simp only [ENNReal.tsum_add]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨hFull 0,hFull 1⟩,hFull 2⟩
  have hO : (∑' p, envelopeActivity ρ 0 j P p) < cap := by
    refine (ENNReal.tsum_le_tsum (fun p => ?_)).trans_lt hOrd
    obtain ⟨f,m,β,col⟩ := p
    cases m <;> simp [P,envelopeActivity,zero_pow (Nat.succ_ne_zero _)]
  obtain ⟨δ,hδ,hδPrice⟩ := MarkedSuccessor.exists_sourceWeight_of_small_ordinaryPrice
    ρ hρ.le j P cap hF hO
  refine ⟨hκ,hκ',hρ,hB,δ,P,fun w => finiteWindowWordsFromSectors (U w),
    fun L => finiteWindowWordsFromSectors (V L),finiteWindowWordsFromSectors Y,
    hδ,hP,hδPrice.trans hCap,(mul_le_mul' le_rfl hδPrice.le).trans_lt hSmall,?_,?_,?_⟩
  · rintro ⟨f,m,β,col⟩ ⟨he,hf,hm⟩
    have hm' : m < 3 := Nat.lt_succ_of_le hm
    simpa only [P,tag,finiteWindowWordsFromSectors,dite_eq_left hm'] using
      hPlane ⟨m,hm'⟩ ⟨f,β,col⟩ he hf
  · filter_upwards [eventually_all.mpr hPhysical,hRead] with L hL hR
    intro hpos
    have hUniform := eventually_all.mpr fun m : Fin 3 => (hL m hpos).2.1
    refine ⟨?_,?_,?_⟩
    · rintro ⟨f,m,β,col⟩ ⟨he,hf,hm⟩
      have hm' : m < 3 := Nat.lt_succ_of_le hm
      simpa only [torusReceivingWordMass,mass,tag,P,finiteWindowWordsFromSectors,dite_eq_left hm'] using
        (hL ⟨m,hm'⟩ hpos).1 ⟨f,β,col⟩ he hf
    · filter_upwards [hUniform,hR hpos] with N hN hS
      refine ⟨?_,hS⟩
      rintro ⟨f,m,β,col⟩ ⟨he,hf,hm⟩
      have hm' : m < 3 := Nat.lt_succ_of_le hm
      simpa only [torusReceivingWordMass,mass,tag,P,finiteWindowWordsFromSectors,dite_eq_left hm'] using
        hN ⟨m,hm'⟩ ⟨f,β,col⟩ he hf
    · rintro ⟨f,m,β,col⟩ ⟨he,hf,hm⟩
      have hm' : m < 3 := Nat.lt_succ_of_le hm
      simpa only [finiteWindowWordsFromSectors,dite_eq_left hm'] using
        (hL ⟨m,hm'⟩ hpos).2.2 ⟨f,β,col⟩ he hf
  · rintro ⟨f,m,β,col⟩ ⟨he,hf,hm⟩
    have hm' : m < 3 := Nat.lt_succ_of_le hm
    simpa only [torusReceivingWordMass,mass,finiteWindowWordsFromSectors,dite_eq_left hm'] using
      hPeriod ⟨m,hm'⟩ ⟨f,β,col⟩ he hf

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

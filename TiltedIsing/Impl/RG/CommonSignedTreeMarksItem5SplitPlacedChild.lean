-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SplitNormalizedWeight

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SourcePinExchange
import Mathlib.Tactic

/-! # Fixed-label child envelopes for the mixed two-source split -/

@[expose] public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- The absolute query recovered from a singly sourced child placement. -/
def item5PlacedSingletonSlot {n : ℕ} {u : Pt} (l : Fin n → JetLeg)
    (p : Item5SourcePlacement n 0 u) : Item5RemainderSlot :=
  ⟨[p.2.val 0], n, l, p.1⟩

/-- The full weight of a placed singleton, including its field factorial. -/
noncomputable def item5PlacedSingletonWeight {n : ℕ} {u : Pt}
    (l : Fin n → JetLeg) (p : Item5SourcePlacement n 0 u) (κ b s : ℝ) : ENNReal :=
  ENNReal.ofReal (item5SourceFieldWeight b s n 1 (jetWordOrder l) *
    Real.exp (κ * wickSpatialLength (wickSpatialSites s (Fin.append p.1 (anchor ∘ p.2.val)))))

/-- The original recursive remainder at this degree and leg word, after
moving its first source to the requested anchor. -/
noncomputable def item5PlacedSingletonMass {n : ℕ} (l : Fin n → JetLeg)
    (A : Item5RemainderSlot → Item5AddressFamily) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (κ b s : ℝ) (u : Pt) (r : Item5SourcePlacement n 0 0) : ENNReal :=
  let p := item5TranslateSourcePlacement n 0 0 u r
  item5PlacedSingletonWeight l p κ b s * (A (item5PlacedSingletonSlot l p)).cutoffMass F w

/-- Restrict the original occurrence envelope to a fixed degree and leg
word. Each relative placement maps to its original query, so the same
majorant serves at every absolute anchor. -/
theorem item5PlacedSingletonMass_env_of_occurrences {n : ℕ} (hn : 2 ≤ n) (l : Fin n → JetLeg)
    (A : Item5RemainderSlot → Item5AddressFamily) (T : Item5RelativeOccurrenceTransport A)
    (F : Item5Cutoff) (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (κ b s : ℝ) {cap : ENNReal}
    (h : Env (item5RelativeOccurrenceRow A (T 0) F w κ b s s) cap) :
    Env (item5PlacedSingletonMass l A F w κ b s) cap := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, (Nat.sub_add_cancel hn).symm⟩
  obtain ⟨B, hrow, hsum⟩ := item5RelativeCutoffMass_env_of_occurrences A T F w κ b s s h
  let f (r : Item5SourcePlacement (k + 2) 0 0) : Item5RelativeSourceSlot 0 := ⟨k, r, l⟩
  have hf : Function.Injective f := fun a c h => by
    have hp := Sigma.mk.inj_iff.mp h
    exact congrArg Prod.fst (eq_of_heq hp.2)
  refine ⟨B ∘ f, fun u r => ?_,
    (ENNReal.tsum_comp_le_tsum_of_injective hf B).trans hsum⟩
  have eqSlot : (f r).atAnchor u =
      item5PlacedSingletonSlot l (item5TranslateSourcePlacement (k + 2) 0 0 u r) := by
    simp only [f, Item5RelativeSourceSlot.atAnchor, item5PlacedSingletonSlot, List.ofFn_succ,
      List.ofFn_zero]
  exact show _ ≤ B (f r) from by
    simpa only [eqSlot, item5PlacedSingletonMass, item5PlacedSingletonWeight,
      item5SourceFieldWeight, Item5RelativeSourceSlot.weight, f] using hrow u (f r)

/-- The actual running singleton coefficient in the same child units as
the recursive remainder. -/
noncomputable def item5PlacedSingletonLocal {n : ℕ} (l : Fin n → JetLeg)
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) (κ b s : ℝ) (u : Pt)
    (r : Item5SourcePlacement n 0 0) : ENNReal :=
  let p := item5TranslateSourcePlacement n 0 0 u r
  let edge := p.2.val 0
  item5PlacedSingletonWeight l p κ b s * ‖sourceLocal edge (Γ edge) n l p.1‖ₑ

/-- The local request has three edge directions and only the on-site
relative placement. Its size is the cap on one flavor entry of the
absolute-edge schedule. -/
theorem item5PlacedSingletonLocal_env_of_activity {n : ℕ} (l : Fin n → JetLeg)
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) (κ b s C : ℝ)
    (hΓ : ∀ e v w, ‖Γ e v w‖ ≤ C) :
    Env (item5PlacedSingletonLocal l Γ κ b s) (3 * ENNReal.ofReal (b ^ 2 / 2 * C)) := by
  by_cases hn : n = 2
  · subst n
    let K := ENNReal.ofReal (b ^ 2 / 2 * C)
    let B (p : Item5SourcePlacement 2 0 0) := if p.1 = 0 then K else 0
    refine ⟨B, ?_, ?_⟩
    · intro u r
      let p := item5TranslateSourcePlacement 2 0 0 u r
      let e := p.2.val 0
      have he : anchor e = u := p.2.property
      have hpos : p.1 = (fun _ => anchor e) ↔ r.1 = 0 := by
        rw [he]
        constructor
        · intro h
          funext i
          have hi : r.1 i + (u - 0) = u := congrFun h i
          rw [sub_zero, add_eq_right] at hi
          exact hi
        · intro h
          ext i
          change (r.1 i + (u - 0)).1 = u.1
          simp [h]
          change (r.1 i + (u - 0)).2 = u.2
          simp [h]
      have hΓ' := item5_enorm_sourceLocal_le_of_activity e (Γ e) (hΓ e) 2 l p.1
      change item5PlacedSingletonWeight l p κ b s * ‖sourceLocal e (Γ e) 2 l p.1‖ₑ ≤ B r
      split_ifs at hΓ' with h
      · have hsites : wickSpatialSites s (Fin.append p.1 (anchor ∘ p.2.val)) =
            {s • rgIntegerDisplacement u} := by
          ext z
          simp only [wickSpatialSites, Finset.mem_image, Finset.mem_univ, true_and,
            Finset.mem_singleton]
          constructor
          · rintro ⟨i, rfl⟩
            refine Fin.addCases (fun k => ?_) (fun k => ?_) i
            · simp [h.2.1, he]
            · rw [Fin.eq_zero k]
              rw [Fin.append_right]
              exact congrArg (fun w => s • rgIntegerDisplacement w) he
          · rintro rfl
            refine ⟨Fin.natAdd 2 (0 : Fin 1), ?_⟩
            rw [Fin.append_right]
            exact congrArg (fun w => s • rgIntegerDisplacement w) he
        have hcost : wickSpatialLength (wickSpatialSites s (Fin.append p.1 (anchor ∘ p.2.val))) = 0 := by
          rw [hsites, wickSpatialLength_eq_sqrt_diam _ (by simp)]
          simp
        rw [show B r = K from ite_eq_left (hpos.mp h.2.1)]
        refine (mul_le_mul_right hΓ' _).trans_eq ?_
        rw [item5PlacedSingletonWeight, item5SourceFieldWeight, h.2.2, hcost,
          show -engineeringDimension 2 1 = 0 by norm_num [engineeringDimension]]
        simp only [Real.rpow_zero, pow_zero, mul_zero, Real.exp_zero, mul_one]
        norm_num [K, ← ENNReal.ofReal_mul (by positivity : 0 ≤ b ^ 2 / 2)]
      · rw [le_antisymm hΓ' zero_le, mul_zero]
        exact zero_le
    · rw [ENNReal.tsum_prod' (f := B)]
      have hx : ∀ x : Fin 2 → Pt, (∑' e : Item5PinnedSources 0 0, B (x, e)) =
          if x = 0 then 3 * K else 0 := by
        intro x
        rw [← pinnedSingletonDirections.tsum_eq (fun e => B (x, e))]
        by_cases h : x = 0 <;> simp [B, h, tsum_fintype, nsmul_eq_mul]
      simp_rw [hx]
      rw [tsum_eq_single 0]
      · simp [K]
      · intro x hx
        simp [hx]
  · refine ⟨fun _ => 0, ?_, by simp⟩
    intro u r
    simp [item5PlacedSingletonLocal, sourceLocal, liftBilinear, sourceRGRawSector, hn]

end TiltedIsing.Impl.RG.Packet3

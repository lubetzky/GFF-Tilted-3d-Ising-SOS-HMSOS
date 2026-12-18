-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedInitialWordSum

/-! # Signed stage-zero sum on the full exterior coordinate space -/

public section

open MeasureTheory
open TiltedIsing.Impl.Reference GMT20Parameters TwoBlock Packet7R1
open TiltedIsing.Impl.Grassmann
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TwoRun

/-- The signed read on each positive even exterior degree supplies the
coordinate series of the full word family for a tame output. -/
theorem stagedInitialCoordinate_hasSum_of_degreeRead
    (w : Window) {m : ℕ} (V : ∀ p : StagedInitialWordIndex m, VM p.1.val m)
    (J : (Fin m → ℤˣ) → Fin m → ReferenceUVSquareTorus (stagedTorus w) → ℂ)
    (a : PreparedCoords w)
    (ha : ∀ S : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L)),
      (S = ∅ ∨ ¬ Even S.card) → a S = 0) :
    let T := stagedTorus w
    letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
    let read (p : StagedInitialWordIndex m)
        (S : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L))) :=
      ∫ᵛ x, (basis _).coord S (stagedWedge w p.2.1 (fun _ => []) (x ∘ Sum.inl)) *
        ∏ i, J p.2.2 i (referenceUV_toSquareTorus T (x (.inr i)))
        ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T (V p)]
    (∀ S (h : Even S.card ∧ 0 < S.card),
      (∑ ω : Fin m → ℤˣ, ∑ β : Fin S.card → Bool × Bool, read ⟨⟨S.card, h⟩, β, ω⟩ S) =
        a S) →
    ∀ S, HasSum (fun p => read p S) (a S) := by
  classical
  intro T read hRead S
  letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
  have hZero (p : StagedInitialWordIndex m) (hp : S.card ≠ p.1.val) : read p S = 0 := by
    have hz (x : Pos p.1.val m) :
        (basis _).coord S (stagedWedge w p.2.1 (fun _ => []) (x ∘ Sum.inl)) = 0 :=
      coord_ιMulti_gen_eq_zero_of_card_ne _ S hp
    simp only [read, hz, zero_mul, VectorMeasure.integral_zero]
  by_cases h : Even S.card ∧ 0 < S.card
  · let e : ((Fin m → ℤˣ) × (Fin S.card → Bool × Bool)) ↪ StagedInitialWordIndex m :=
      ⟨fun p => ⟨⟨S.card, h⟩, p.2, p.1⟩, by
        intro p q hpq
        have hpair : (p.2, p.1) = (q.2, q.1) := eq_of_heq (Sigma.mk.inj_iff.mp hpq).2
        exact Prod.ext (congrArg Prod.snd hpair) (congrArg Prod.fst hpair)⟩
    have hSupport (p : StagedInitialWordIndex m) (hp : p ∉ Finset.univ.map e) :
        read p S = 0 := by
      apply hZero
      intro hEq
      apply hp
      obtain ⟨⟨f, hf⟩, β, ω⟩ := p
      dsimp only at hEq
      subst f
      exact Finset.mem_map.mpr ⟨(ω, β), Finset.mem_univ _, rfl⟩
    have hSum : HasSum (fun p => read p S) (∑ p ∈ Finset.univ.map e, read p S) :=
      hasSum_sum_of_ne_finset_zero hSupport
    rw [Finset.sum_map, Fintype.sum_prod_type] at hSum
    exact hRead S h ▸ hSum
  · have hNot : S = ∅ ∨ ¬ Even S.card := by
      by_cases he : Even S.card
      · exact Or.inl (Finset.card_eq_zero.mp (Nat.eq_zero_of_not_pos (fun hp => h ⟨he, hp⟩)))
      · exact Or.inr he
    have hz : (fun p : StagedInitialWordIndex m => read p S) = 0 := by
      funext p
      exact hZero p (fun hp => h (hp.symm ▸ p.1.property))
    rw [hz, ha S hNot]
    exact hasSum_zero

end TiltedIsing.Impl.RG.Weak51.FiniteWindow

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneChildDegreeMass
import Mathlib.Tactic

/-! # Literal jet queries of the bare plane child -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge
open scoped ENNReal

/-- The derivative weight on the ordinary bare child is one at every
nonzero row. Passing to full ordered jet words at the literal spatial
pivot adds exactly the zero-jet embedding, with no new multiplicity. -/
theorem uvPlaneChild_pinnedJetMass_eq_zeroJet
    {n : ℕ} (pivot : Fin n) (pin : Pt) (κ s : ℝ)
    (amp : (Fin n → Fin 4) → (Fin n → Pt) → ℂ) :
    let row (a : Fin n → JetLeg) (x : Fin n → Pt) :=
      if ∀ i, (a i).2 = JetMultiIndex.zero then amp (Prod.fst ∘ a) x else 0
    (∑' v : {v : Fin n → JetLeg × Pt // (v pivot).2 = pin},
      ENNReal.ofReal (s ^ jetWordOrder (Prod.fst ∘ v.val)) *
        ENNReal.ofReal (jetPositionWeight κ s (Prod.snd ∘ v.val)) *
          ‖row (Prod.fst ∘ v.val) (Prod.snd ∘ v.val)‖ₑ) =
      ∑' α, ∑' x : Fin n → Pt, if x pivot = pin then
        ENNReal.ofReal (jetPositionWeight κ s x) * ‖amp α x‖ₑ else 0 := by
  intro row
  let X : Set (Fin n → Pt) := {x | x pivot = pin}
  let V := {v : Fin n → JetLeg × Pt // (v pivot).2 = pin}
  let e (a : (Fin n → Fin 4) × X) : V :=
    ⟨fun i => ((a.1 i, JetMultiIndex.zero), a.2.val i), a.2.property⟩
  let f (v : V) := ENNReal.ofReal (s ^ jetWordOrder (Prod.fst ∘ v.val)) *
    ENNReal.ofReal (jetPositionWeight κ s (Prod.snd ∘ v.val)) *
      ‖row (Prod.fst ∘ v.val) (Prod.snd ∘ v.val)‖ₑ
  have he : Function.Injective e := by
    intro a b h
    have hv := congrArg Subtype.val h
    refine Prod.ext (funext fun i => ?_) (Subtype.ext (funext fun i => ?_))
    · exact congrArg (fun v : Fin n → JetLeg × Pt => (v i).1.1) hv
    · exact congrArg (fun v : Fin n → JetLeg × Pt => (v i).2) hv
  have hf : Function.support f ⊆ Set.range e := by
    intro v hv
    have hj : ∀ i, (v.val i).1.2 = JetMultiIndex.zero := by
      by_contra hn
      have hz : row (Prod.fst ∘ v.val) (Prod.snd ∘ v.val) = 0 := ite_eq_right hn
      exact hv (by simp only [f, hz, enorm_zero, mul_zero])
    refine ⟨⟨fun i => (v.val i).1.1, ⟨Prod.snd ∘ v.val, v.property⟩⟩, ?_⟩
    exact Subtype.ext (funext fun i => Prod.ext (Prod.ext rfl (hj i).symm) rfl)
  change (∑' v, f v) = _
  rw [← he.tsum_eq hf, ENNReal.tsum_prod']
  apply tsum_congr
  intro α
  let A (x : Fin n → Pt) := ENNReal.ofReal (jetPositionWeight κ s x) * ‖amp α x‖ₑ
  have hz :
      jetWordOrder (fun i : Fin n => (α i, JetMultiIndex.zero)) = 0 := by
    simp [jetWordOrder, JetMultiIndex.order, JetMultiIndex.zero]
  have ha (x : X) : f (e (α,x)) = A x.val := by
    change ENNReal.ofReal (s ^ jetWordOrder (fun i => (α i, JetMultiIndex.zero))) *
      ENNReal.ofReal (jetPositionWeight κ s x.val) *
        ‖(if ∀ _ : Fin n, JetMultiIndex.zero = JetMultiIndex.zero then amp α x.val else 0)‖ₑ = _
    simp only [hz, pow_zero, ENNReal.ofReal_one, one_mul, implies_true, ite_true, A]
  simp_rw [ha]
  exact (tsum_subtype X A).trans (tsum_congr fun x => by
    by_cases hp : x pivot = pin <;> simp [X, A, Set.indicator, hp])

end TiltedIsing.Impl.RG.Packet3

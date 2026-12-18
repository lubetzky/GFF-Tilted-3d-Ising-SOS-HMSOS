-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Frozen.Defs.IsErasureBond
import TiltedIsing.Frozen.PhaseTree.WellDefined

/-!
# Provider for `TiltedIsing.erasure_existsUnique`

The unique binary configuration associated with the middle edge of the phase tree.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal ContDiff

namespace TiltedIsing
namespace Impl

private theorem ssc_symm (n Θ₁ Θ₂ : ℕ+) (σ : ℤ × ℤ × ℤ → Bool) {c c' : ℤ × ℤ × ℤ}
    (h : Quot.mk (SameSpinComponent n Θ₁ Θ₂ σ) c = Quot.mk _ c') :
    SameSpinComponent n Θ₁ Θ₂ σ c c' := by
  have hsym : ∀ {a b : ℤ × ℤ × ℤ},
      (σ a = σ b ∧ (StarAdj a b ∨ InPeriodLattice n Θ₁ Θ₂ (b - a))) →
        (σ b = σ a ∧ (StarAdj b a ∨ InPeriodLattice n Θ₁ Θ₂ (a - b))) := by
    intro a b ⟨h1, h2⟩
    refine ⟨h1.symm, ?_⟩
    rcases h2 with h2 | ⟨x, y, hxy⟩
    · left
      obtain ⟨h3, h4⟩ := h2
      exact ⟨fun e => h3 e.symm, by nlinarith [h4]⟩
    · right
      refine ⟨-x, -y, ?_⟩
      have : b - a = _ := hxy
      ext <;> simp [Prod.ext_iff] at this ⊢ <;> omega
  have : Std.Symm
      (fun a b : ℤ × ℤ × ℤ ↦
        σ a = σ b ∧ (StarAdj a b ∨ InPeriodLattice n Θ₁ Θ₂ (b - a))) := ⟨fun a b => hsym⟩
  have inst2 : Std.Symm (SameSpinComponent n Θ₁ Θ₂ σ) := Relation.ReflTransGen.stdSymm
  have hS : ∀ {a b}, SameSpinComponent n Θ₁ Θ₂ σ a b →
      SameSpinComponent n Θ₁ Θ₂ σ b a :=
    fun {a b} hab => inst2.symm a b hab
  have := Quot.eqvGen_exact h
  clear h
  induction this with
  | rel a b hab => exact hab
  | refl a => exact Relation.ReflTransGen.refl
  | symm a b _ ih => exact hS ih
  | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2

/-- Well-definedness of the surface erasure `ℰ(σ)`: the unique periodic binary configuration whose
disagreement set is the end-separating plaquette component and which is occupied at the lower end.
-/
theorem erasure_existsUnique (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (σ : tiltedConfigs n Θ₁ Θ₂ M) :
    ∃! τ : ℤ × ℤ × ℤ → Bool,
      (∀ c : ℤ × ℤ × ℤ,
        τ (c.1 + ((n : ℕ) : ℤ), c.2.1, c.2.2 - ((Θ₁ : ℕ) : ℤ)) = τ c ∧
          τ (c.1, c.2.1 + ((n : ℕ) : ℤ), c.2.2 - ((Θ₂ : ℕ) : ℤ)) = τ c) ∧
      (∀ b' : (ℤ × ℤ × ℤ) × Fin 3,
        τ b'.1 ≠ τ (b'.1 + unitVec b'.2) ↔ IsErasureBond n Θ₁ Θ₂ M σ b') ∧
      τ (0, 0, -(M : ℤ) - ((Θ₁ : ℕ) : ℤ) - ((Θ₂ : ℕ) : ℤ) - 1) = true := by
  have h := phaseTree_wellDefined n Θ₁ Θ₂ M σ.1 σ.2
  have hT := h.2.2.1
  have hodd := h.2.2.2.2.2.2.1
  have h6 := h.2.2.2.2.2.1
  have h8 := h.2.2.2.2.2.2.2
  set p := Classical.choose (hT.existsUnique_path
      (Quot.mk _ (0, 0, -(M : ℤ) - ((Θ₁ : ℕ) : ℤ) - ((Θ₂ : ℕ) : ℤ) - 1))
      (Quot.mk _ (0, 0, (M : ℤ) + 1))) with hp
  have hpp : p.IsPath := (Classical.choose_spec (hT.existsUnique_path
      (Quot.mk _ (0, 0, -(M : ℤ) - ((Θ₁ : ℕ) : ℤ) - ((Θ₂ : ℕ) : ℤ) - 1))
      (Quot.mk _ (0, 0, (M : ℤ) + 1)))).1
  have hK := hodd p hpp
  have hlen : 0 < p.length := hK.pos
  have hadj := p.adj_getVert_succ (i := (p.length - 1) / 2) (by omega)
  have hidx : (p.length - 1) / 2 + 1 = (p.length + 1) / 2 := by
    obtain ⟨k, hk⟩ := hK
    omega
  rw [hidx] at hadj
  have hE : erasureMiddleEdge n Θ₁ Θ₂ M σ =
      (p.getVert ((p.length - 1) / 2), p.getVert ((p.length + 1) / 2)) := rfl
  obtain ⟨_, hr⟩ := (SimpleGraph.fromRel_adj _ _ _).1 hadj
  obtain ⟨c, i, hci, h1, h2⟩ : ∃ c i, σ.1 c ≠ σ.1 (c + unitVec i) ∧
      ((Quot.mk _ c = p.getVert ((p.length - 1) / 2) ∧
          Quot.mk _ (c + unitVec i) = p.getVert ((p.length + 1) / 2)) ∨
        (Quot.mk _ (c + unitVec i) = p.getVert ((p.length - 1) / 2) ∧
          Quot.mk _ c = p.getVert ((p.length + 1) / 2))) ∧ True := by
    rcases hr with ⟨c, i, hci, e1, e2⟩ | ⟨c, i, hci, e1, e2⟩
    · exact ⟨c, i, hci, Or.inl ⟨e1, e2⟩, trivial⟩
    · exact ⟨c, i, hci, Or.inr ⟨e2, e1⟩, trivial⟩
  have hEq : ∀ b' : (ℤ × ℤ × ℤ) × Fin 3,
      IsErasureBond n Θ₁ Θ₂ M σ b' ↔
        SamePlaquetteComponent n Θ₁ Θ₂ σ.1 (c, i) b' := by
    intro b'
    constructor
    · rintro ⟨b, hb, orient, hs⟩
      have hb0 : SamePlaquetteComponent n Θ₁ Θ₂ σ.1 (c, i) b := by
        refine h6 (c, i) b hci hb ?_
        rw [hE] at orient
        rcases h1 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
          rcases orient with o | o <;>
            obtain ⟨o1, o2⟩ := Prod.mk.inj o
        · left
          exact ⟨ssc_symm n Θ₁ Θ₂ σ.1 (e1.trans o1.symm),
            ssc_symm n Θ₁ Θ₂ σ.1 (e2.trans o2.symm)⟩
        · right
          exact ⟨ssc_symm n Θ₁ Θ₂ σ.1 (e1.trans o1.symm),
            ssc_symm n Θ₁ Θ₂ σ.1 (e2.trans o2.symm)⟩
        · right
          exact ⟨ssc_symm n Θ₁ Θ₂ σ.1 (e2.trans o2.symm),
            ssc_symm n Θ₁ Θ₂ σ.1 (e1.trans o1.symm)⟩
        · left
          exact ⟨ssc_symm n Θ₁ Θ₂ σ.1 (e2.trans o2.symm),
            ssc_symm n Θ₁ Θ₂ σ.1 (e1.trans o1.symm)⟩
      exact hb0.trans hs
    · intro hs
      refine ⟨(c, i), hci, ?_, hs⟩
      rw [hE]
      rcases h1 with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · left
        exact Prod.ext e1 e2
      · right
        exact Prod.ext e1 e2
  refine (existsUnique_congr fun τ => ?_).1 (h8 (c, i) hci)
  refine and_congr_right fun _ => and_congr_left fun _ => ?_
  exact forall_congr' fun b' => by rw [hEq b']

end Impl
end TiltedIsing

end

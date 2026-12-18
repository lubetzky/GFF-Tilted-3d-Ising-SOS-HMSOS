-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.SmallLocalityFootprints
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-! # Relative bond energy of an embedded modification

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. Relative energy is summed over all direction-labelled
bonds, not over a height-truncated sample. Every nonzero term meets the
modified sheet, and projection is a bijection on these nonzero terms.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

/-- Signed change of the disagreement indicator on a physical bond. -/
def sosLocalityBondWeight (σ τ : Cube → Bool) (b : Bond) : ℤ :=
  (if σ b.1 ≠ σ (b.1 + TiltedIsing.unitVec b.2) then 1 else 0) -
    (if τ b.1 ≠ τ (b.1 + TiltedIsing.unitVec b.2) then 1 else 0)

/-- The same signed weight on a physical bond orbit. The direction remains
part of the orbit label, even if two directions have the same endpoint. -/
def sosLocalityOrbitBondWeight (n Θ₁ Θ₂ : ℕ+)
    (σ τ : Cube ⧸ physicalLattice n Θ₁ Θ₂ → Bool)
    (b : (Cube ⧸ physicalLattice n Θ₁ Θ₂) × Fin 3) : ℤ :=
  (if σ b.1 ≠ σ (b.1 + QuotientAddGroup.mk (TiltedIsing.unitVec b.2)) then 1 else 0) -
    (if τ b.1 ≠ τ (b.1 + QuotientAddGroup.mk (TiltedIsing.unitVec b.2)) then 1 else 0)

/-- Copying preserves the full relative energy per physical bond orbit.
Only the embedded boundary-neighborhood hypotheses are used; arbitrarily
large sorting heights and all three bond directions are retained. -/
theorem sosSmallLocality_relativeBondEnergy_copy
    (n Θ₁ Θ₂ : ℕ+)
    (f : Cube ⧸ physicalLattice n Θ₁ Θ₂ → Bool) (S T : Set Cube)
    (hST : S ⊆ T)
    (hT : Set.InjOn (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) T)
    (hnb : ∀ j : Fin 3, ∀ c ∈ S,
      c + TiltedIsing.unitVec j ∈ T ∧ c - TiltedIsing.unitVec j ∈ T)
    (σ τ : LocalCopy.LiftedState
      (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) f S) :
    (∑' b : (Cube ⧸ physicalLattice n Θ₁ Θ₂) × Fin 3,
      sosLocalityOrbitBondWeight n Θ₁ Θ₂
        (LocalCopy.copy _ f S σ).1 (LocalCopy.copy _ f S τ).1 b) =
      ∑' b : Bond, sosLocalityBondWeight σ.1 τ.1 b := by
  let π : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂ := QuotientAddGroup.mk
  let g := sosLocalityBondWeight σ.1 τ.1
  let w := sosLocalityOrbitBondWeight n Θ₁ Θ₂
    (LocalCopy.copy π f S σ).1 (LocalCopy.copy π f S τ).1
  let enc (b : Bond) : (Cube ⧸ physicalLattice n Θ₁ Θ₂) × Fin 3 := (π b.1, b.2)
  have haffect (b : Bond) (hb : g b ≠ 0) :
      b.1 ∈ S ∨ b.1 + TiltedIsing.unitVec b.2 ∈ S := by
    by_contra hn
    have hnot := not_or.mp hn
    apply hb
    simp only [g, sosLocalityBondWeight, σ.2 _ hnot.1, σ.2 _ hnot.2,
      τ.2 _ hnot.1, τ.2 _ hnot.2, sub_self]
  have hend (b : Bond) (hb : g b ≠ 0) :
      b.1 ∈ T ∧ b.1 + TiltedIsing.unitVec b.2 ∈ T := by
    rcases haffect b hb with hc | hc
    · exact ⟨hST hc, (hnb b.2 b.1 hc).1⟩
    · exact ⟨by simpa only [add_sub_cancel_right] using
        (hnb b.2 (b.1 + TiltedIsing.unitVec b.2) hc).2, hST hc⟩
  have hweight (b : Bond) (hb : b.1 ∈ T ∧ b.1 + TiltedIsing.unitVec b.2 ∈ T) :
      w (enc b) = g b := by
    have hσ₀ := LocalCopy.copy_on_neighborhood π f S hST hT σ hb.1
    have hσ₁ := LocalCopy.copy_on_neighborhood π f S hST hT σ hb.2
    have hτ₀ := LocalCopy.copy_on_neighborhood π f S hST hT τ hb.1
    have hτ₁ := LocalCopy.copy_on_neighborhood π f S hST hT τ hb.2
    change sosLocalityOrbitBondWeight n Θ₁ Θ₂ _ _ (π b.1, b.2) = _
    simp only [sosLocalityOrbitBondWeight, sosLocalityBondWeight, enc, π,
      ← QuotientAddGroup.mk_add, hσ₀, hσ₁, hτ₀, hτ₁, g]
  have hqaffect (q : (Cube ⧸ physicalLattice n Θ₁ Θ₂) × Fin 3) (hq : w q ≠ 0) :
      q.1 ∈ π '' S ∨ q.1 + π (TiltedIsing.unitVec q.2) ∈ π '' S := by
    by_contra hn
    have hnot := not_or.mp hn
    apply hq
    have hs := (LocalCopy.copy π f S σ).2 _ hnot.2
    have ht := (LocalCopy.copy π f S τ).2 _ hnot.2
    dsimp only [π] at hs ht
    simp only [w, sosLocalityOrbitBondWeight, π, hs, ht,
      (LocalCopy.copy π f S σ).2 _ hnot.1, (LocalCopy.copy π f S σ).2 _ hnot.2,
      (LocalCopy.copy π f S τ).2 _ hnot.1, (LocalCopy.copy π f S τ).2 _ hnot.2,
      sub_self]
  have hcover (q : (Cube ⧸ physicalLattice n Θ₁ Θ₂) × Fin 3) (hq : w q ≠ 0) :
      ∃ b : Bond, enc b = q ∧ g b ≠ 0 := by
    have hrep : ∃ b : Bond, enc b = q ∧ b.1 ∈ T ∧ b.1 + TiltedIsing.unitVec b.2 ∈ T := by
      rcases hqaffect q hq with hbase | htip
      · obtain ⟨c, hc, he⟩ := hbase
        exact ⟨(c, q.2), Prod.ext he rfl, hST hc, (hnb q.2 c hc).1⟩
      · obtain ⟨c, hc, he⟩ := htip
        refine ⟨(c - TiltedIsing.unitVec q.2, q.2), ?_,
          (hnb q.2 c hc).2, ?_⟩
        · change (π (c - TiltedIsing.unitVec q.2), q.2) = q
          apply Prod.ext
          · change QuotientAddGroup.mk (c - TiltedIsing.unitVec q.2) = q.1
            dsimp only [π] at he
            rw [QuotientAddGroup.mk_sub, he]
            exact add_sub_cancel_right _ _
          · rfl
        · simpa only [sub_add_cancel] using hST hc
    obtain ⟨b, hb, hb₀, hb₁⟩ := hrep
    refine ⟨b, hb, ?_⟩
    rw [← hweight b ⟨hb₀, hb₁⟩, hb]
    exact hq
  apply tsum_eq_tsum_of_ne_zero_bij (fun b : Function.support g => enc b.1)
  · intro b c he
    apply Subtype.ext
    have hdir : b.1.2 = c.1.2 :=
      congrArg (fun q : (Cube ⧸ physicalLattice n Θ₁ Θ₂) × Fin 3 => q.2) he
    have hbase : π b.1.1 = π c.1.1 :=
      congrArg (fun q : (Cube ⧸ physicalLattice n Θ₁ Θ₂) × Fin 3 => q.1) he
    exact Prod.ext (hT (hend b.1 b.2).1 (hend c.1 c.2).1 hbase) hdir
  · intro q hq
    obtain ⟨b, hb, hnonzero⟩ := hcover q hq
    exact ⟨⟨b, hnonzero⟩, hb⟩
  · intro b
    exact hweight b.1 (hend b.1 b.2)

end
end TiltedIsing.Impl.Sos
end

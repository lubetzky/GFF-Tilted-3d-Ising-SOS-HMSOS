-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.SmallLocalityEnergy
public import TiltedIsing.Impl.Sos.SmallLocalityHistoryLift
public import TiltedIsing.Impl.Interface.ReplacementPatchCarrier
import Mathlib.Topology.Algebra.InfiniteSum.Group

/-! # Physical orbit energies are the frozen Ising energies

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. The relative bond-orbit sum is identified with the
frozen energy, using the proved fundamental-cell face-orbit bijection.
All three physical directions and the occupied-side labels are retained.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section

/-- Actual disagreeing direction-labelled bonds of a physical quotient spin field. -/
def sosLocalityOrbitBonds (n Θ₁ Θ₂ : ℕ+)
    (σ : Cube ⧸ physicalLattice n Θ₁ Θ₂ → Bool) :
    Set ((Cube ⧸ physicalLattice n Θ₁ Θ₂) × Fin 3) :=
  {b | σ b.1 ≠ σ (b.1 + QuotientAddGroup.mk (TiltedIsing.unitVec b.2))}

/-- The number of disagreeing physical bond orbits equals the frozen Ising
energy of the actual periodic surface. The finiteness is derived from its
finite-volume carrier rather than supplied as an energy premise. -/
theorem sosSmallLocality_orbitBonds_finite_energy
    (n Θ₁ Θ₂ : ℕ+) (σ : PeriodicTorusSurface n Θ₁ Θ₂) :
    (sosLocalityOrbitBonds n Θ₁ Θ₂ (sosSmallLocality_surfaceSpin σ)).Finite ∧
      (sosLocalityOrbitBonds n Θ₁ Θ₂ (sosSmallLocality_surfaceSpin σ)).ncard =
        TiltedIsing.isingEnergy n σ.1 := by
  let E : Set (((Cube ⧸ physicalLattice n Θ₁ Θ₂) × Fin 3) × Bool) :=
    (fun q : OrientedReferenceFace =>
      ((QuotientAddGroup.mk q.1.1, q.1.2), q.2)) '' orientedReferenceFaces σ.1
  have harea : E.Finite ∧ E.ncard = TiltedIsing.isingEnergy n σ.1 := by
    let P (L : AddSubgroup Cube) : Prop :=
      ((fun q : OrientedReferenceFace =>
        (((QuotientAddGroup.mk q.1.1 : Cube ⧸ L), q.1.2), q.2)) ''
          orientedReferenceFaces σ.1).Finite ∧
      ((fun q : OrientedReferenceFace =>
        (((QuotientAddGroup.mk q.1.1 : Cube ⧸ L), q.1.2), q.2)) ''
          orientedReferenceFaces σ.1).ncard = TiltedIsing.isingEnergy n σ.1
    have hp : P (quotientPhysicalPeriods (tiltedTorusQuotientCarrier n Θ₁ Θ₂)) :=
      interfaceQuotientFaces_finite_area n Θ₁ Θ₂ _ σ.1 (Classical.choose_spec σ.2)
    exact Eq.mp (congrArg P (interface_quotientPhysicalPeriods n Θ₁ Θ₂)) hp
  have hlabel (q : ((Cube ⧸ physicalLattice n Θ₁ Θ₂) × Fin 3) × Bool) (hq : q ∈ E) :
      q.2 = sosSmallLocality_surfaceSpin σ q.1.1 := by
    obtain ⟨r, hr, rfl⟩ := hq
    exact hr.2.symm
  have hinj : Set.InjOn Prod.fst E := by
    intro q hq r hr he
    apply Prod.ext he
    exact (hlabel q hq).trans
      ((congrArg (sosSmallLocality_surfaceSpin σ) (congrArg Prod.fst he)).trans (hlabel r hr).symm)
  have himage : Prod.fst '' E = sosLocalityOrbitBonds n Θ₁ Θ₂ (sosSmallLocality_surfaceSpin σ) := by
    ext b
    constructor
    · rintro ⟨q, ⟨r, hr, rfl⟩, rfl⟩
      change sosSmallLocality_surfaceSpin σ (QuotientAddGroup.mk r.1.1) ≠
        sosSmallLocality_surfaceSpin σ
          (QuotientAddGroup.mk r.1.1 + QuotientAddGroup.mk (TiltedIsing.unitVec r.1.2))
      rw [← QuotientAddGroup.mk_add]
      exact hr.1
    · intro hb
      obtain ⟨c, hc⟩ := Quotient.exists_rep b.1
      refine ⟨((b.1, b.2), sosSmallLocality_surfaceSpin σ b.1), ?_, rfl⟩
      refine ⟨((c, b.2), σ.1 c), ?_, ?_⟩
      · constructor
        · change σ.1 c ≠ σ.1 (c + TiltedIsing.unitVec b.2)
          change sosSmallLocality_surfaceSpin σ b.1 ≠
            sosSmallLocality_surfaceSpin σ
              (b.1 + QuotientAddGroup.mk (TiltedIsing.unitVec b.2)) at hb
          rw [← hc, ← QuotientAddGroup.mk_add] at hb
          exact hb
        · rfl
      · exact Prod.ext (Prod.ext hc rfl) (by rw [← hc]; rfl)
  exact ⟨himage ▸ harea.1.image Prod.fst, by rw [← himage, hinj.ncard_image, harea.2]⟩

/-- Summing the actual orbit disagreement indicator is exactly the frozen
energy, as an integer. -/
theorem sosSmallLocality_orbitBondIndicator_tsum
    (n Θ₁ Θ₂ : ℕ+) (σ : PeriodicTorusSurface n Θ₁ Θ₂) :
    (∑' b : (Cube ⧸ physicalLattice n Θ₁ Θ₂) × Fin 3,
      if b ∈ sosLocalityOrbitBonds n Θ₁ Θ₂ (sosSmallLocality_surfaceSpin σ)
        then (1 : ℤ) else 0) = TiltedIsing.isingEnergy n σ.1 := by
  obtain ⟨hf, he⟩ := sosSmallLocality_orbitBonds_finite_energy n Θ₁ Θ₂ σ
  rw [tsum_eq_sum (s := hf.toFinset) (by
    intro b hb
    exact if_neg (by simpa using hb))]
  calc
    _ = ∑ _b ∈ hf.toFinset, (1 : ℤ) := by
      apply Finset.sum_congr rfl
      intro b hb
      exact if_pos (hf.mem_toFinset.mp hb)
    _ = TiltedIsing.isingEnergy n σ.1 := by
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [← Set.ncard_eq_toFinset_card _ hf, he]

/-- The orbit relative-energy sum is the difference of the two frozen
energies, with both orbit-indicator sums proved finite. -/
theorem sosSmallLocality_orbitBondWeight_tsum
    (n Θ₁ Θ₂ : ℕ+) (σ τ : PeriodicTorusSurface n Θ₁ Θ₂) :
    (∑' b : (Cube ⧸ physicalLattice n Θ₁ Θ₂) × Fin 3,
      sosLocalityOrbitBondWeight n Θ₁ Θ₂
        (sosSmallLocality_surfaceSpin σ) (sosSmallLocality_surfaceSpin τ) b) =
      (TiltedIsing.isingEnergy n σ.1 : ℤ) - TiltedIsing.isingEnergy n τ.1 := by
  have hsum (ρ : PeriodicTorusSurface n Θ₁ Θ₂) : Summable
      (fun b : (Cube ⧸ physicalLattice n Θ₁ Θ₂) × Fin 3 =>
        if b ∈ sosLocalityOrbitBonds n Θ₁ Θ₂ (sosSmallLocality_surfaceSpin ρ)
          then (1 : ℤ) else 0) := by
    apply summable_of_hasFiniteSupport
    apply (sosSmallLocality_orbitBonds_finite_energy n Θ₁ Θ₂ ρ).1.subset
    intro b hb
    by_contra hn
    exact hb (if_neg hn)
  simp only [sosLocalityOrbitBondWeight, sosLocalityOrbitBonds, Set.mem_setOf_eq] at hsum ⊢
  rw [(hsum σ).tsum_sub (hsum τ)]
  have hσ := sosSmallLocality_orbitBondIndicator_tsum n Θ₁ Θ₂ σ
  have hτ := sosSmallLocality_orbitBondIndicator_tsum n Θ₁ Θ₂ τ
  simp only [sosLocalityOrbitBonds, Set.mem_setOf_eq] at hσ hτ
  exact congrArg₂ (fun a b : ℤ => a - b) hσ hτ

end
end TiltedIsing.Impl.Sos
end

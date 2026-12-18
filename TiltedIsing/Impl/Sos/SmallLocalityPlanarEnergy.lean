-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.SmallLocalityPlanarCoefficient
public import TiltedIsing.Impl.Sos.StackCoverExcess

/-! # Isolated planar excesses and their periodic copies

§3.2.3 [`sec:sos-positive-expansion`], the proof of Lemma 4.13 [`lem:sos-small-locality`]. The isolated inner reference
is copied along with the state. The comparison uses the actual periodic
`axisTorusDefectExcess`, including all three bond directions.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

variable {n Θ₁ Θ₂ : ℕ+}

/-- Copying any pair of finite modifications preserves its physical excess,
expressed using the frozen periodic energy on the right. -/
theorem sosSmallLocality_planarPair_energy
    (φ : PeriodicTorusSurface n Θ₁ Θ₂) (S T : Set Cube) (hS : S.Finite)
    (hST : S ⊆ T)
    (hT : Set.InjOn (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) T)
    (hnb : ∀ j : Fin 3, ∀ c ∈ S,
      c + TiltedIsing.unitVec j ∈ T ∧ c - TiltedIsing.unitVec j ∈ T)
    (σ τ : LocalCopy.LiftedState
      (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
      (sosSmallLocality_surfaceSpin φ) S) :
    ((∑' b : Bond, sosLocalityBondWeight σ.1 τ.1 b : ℤ) : ℝ) =
      (TiltedIsing.isingEnergy n
        (fun c => (LocalCopy.copy _ _ S σ).1 (QuotientAddGroup.mk c)) : ℝ) -
      TiltedIsing.isingEnergy n
        (fun c => (LocalCopy.copy _ _ S τ).1 (QuotientAddGroup.mk c)) := by
  let σ' : PeriodicTorusSurface n Θ₁ Θ₂ :=
    ⟨fun c => (LocalCopy.copy _ _ S σ).1 (QuotientAddGroup.mk c),
      sosSmallLocality_quotientState_periodic φ S hS (LocalCopy.copy _ _ S σ)⟩
  let τ' : PeriodicTorusSurface n Θ₁ Θ₂ :=
    ⟨fun c => (LocalCopy.copy _ _ S τ).1 (QuotientAddGroup.mk c),
      sosSmallLocality_quotientState_periodic φ S hS (LocalCopy.copy _ _ S τ)⟩
  have hσ : sosSmallLocality_surfaceSpin σ' = (LocalCopy.copy _ _ S σ).1 := by
    funext q
    induction q using Quotient.inductionOn with
    | h c => rfl
  have hτ : sosSmallLocality_surfaceSpin τ' = (LocalCopy.copy _ _ S τ).1 := by
    funext q
    induction q using Quotient.inductionOn with
    | h c => rfl
  have he := sosSmallLocality_orbitBondWeight_tsum n Θ₁ Θ₂ σ' τ'
  rw [hσ, hτ, sosSmallLocality_relativeBondEnergy_copy n Θ₁ Θ₂
    (sosSmallLocality_surfaceSpin φ) S T hST hT hnb σ τ] at he
  have hc := congrArg (fun z : ℤ => (z : ℝ)) he
  push_cast at hc
  exact hc

/-- The physical isolated-defect energy is exactly the excess assigned to
its actual periodic copy. This includes defects over an intermediate state,
and is the ingredient of the high/low-test comparison. -/
theorem sosSmallLocality_copyDefect_excess
    (i : Fin 3) (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
    (S T : Set Cube) (hS : S.Finite) (hST : S ⊆ T)
    (hT : Set.InjOn (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) T)
    (hnb : ∀ j : Fin 3, ∀ c ∈ S,
      c + TiltedIsing.unitVec j ∈ T ∧ c - TiltedIsing.unitVec j ∈ T)
    (V : Set Square) (hSV : S ⊆ axisPlanePoint i ⁻¹' V)
    (hV : Set.InjOn (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i) V)
    (τ : LocalCopy.LiftedState
      (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
      (sosSmallLocality_surfaceSpin φ) S)
    (d : SosLocalPlanarDefect i φ S τ) :
    ((∑' b : Bond, sosLocalityBondWeight d.1.1 τ.1 b : ℤ) : ℝ) =
      axisTorusDefectExcess
        (sosSmallLocality_copyDefect i φ hφ S T hS hST hT (hnb 2) V hSV hV τ d) := by
  rw [axisTorusDefectExcess_eq]
  exact sosSmallLocality_planarPair_energy φ S T hS hST hT hnb d.1 τ

/-- Every planar component has nonnegative allocated physical excess.
The result uses the isolated periodic excess of each member, rather than
assuming positivity of a component or of a windowed energy sum. -/
theorem sosSmallLocality_planarComponentExcess_nonneg
    (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
    (S T : Set Cube) (hS : S.Finite) (hST : S ⊆ T)
    (hT : Set.InjOn (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) T)
    (hnb : ∀ j : Fin 3, ∀ c ∈ S,
      c + TiltedIsing.unitVec j ∈ T ∧ c - TiltedIsing.unitVec j ∈ T)
    (V : Fin 2 → Set Square)
    (hSV : ∀ j : Fin 2, S ⊆ axisPlanePoint (j.castAdd 1) ⁻¹' V j)
    (hV : ∀ j : Fin 2, Set.InjOn
      (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ (j.castAdd 1)) (V j))
    (h : SosLocalPlanarHistory φ S) (C : h.overlapGraph.ConnectedComponent) :
    0 ≤ h.componentExcess C := by
  have hm (d : h.Defect) : 0 ≤ h.defectExcess d := by
    cases d with
    | inl a =>
        change 0 ≤ ((∑' b : Bond, sosLocalityBondWeight a.1.1.1 φ.1 b : ℤ) : ℝ)
        exact (sosSmallLocality_copyDefect_excess 0 φ hφ S T hS hST hT hnb
          (V 0) (hSV 0) (hV 0) (sosSmallLocality_baseState φ S) a.1).symm ▸
            Nat.cast_nonneg _
    | inr g =>
        change 0 ≤ ((∑' b : Bond,
          sosLocalityBondWeight g.1.1.1 h.intermediate.1 b : ℤ) : ℝ)
        exact (sosSmallLocality_copyDefect_excess 1 φ hφ S T hS hST hT hnb
          (V 1) (hSV 1) (hV 1) h.intermediate g.1).symm ▸ Nat.cast_nonneg _
  apply Finset.sum_nonneg
  intro d _
  split_ifs
  · exact hm d
  · exact le_rfl

end
end TiltedIsing.Impl.Sos
end

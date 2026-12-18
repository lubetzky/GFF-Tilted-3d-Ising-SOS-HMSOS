-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionQuadraticMeshTrim
import Mathlib.Tactic

/-! # Selection of a single signed quadratic contact by its mesh -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The mass and slope meshes of the signed ordinary Taylor contacts read
the corresponding canonical contact coefficient, with its chart factor. -/
theorem nativePositionContactAtomRead_quadraticMesh
    (D : AdaptedInfraredCutoffData) {L : ℝ} (hL : 0 < L)
    [Fact (0 < packet7InitialRadius D / 2 * L)] (j : ℕ) (w : ℤˣ) (axis : Option (Fin 2))
    (hMode : ∀ n ∈ ({(0,0), (0,-1), (-1,0), (-1,-1)} : Finset (ℤ × ℤ)),
      ∃ hn : n ∈ irModes (packet7InitialRadius D) L,
        irEquiv (packet7InitialRadius D) L (⟨n,hn⟩,w) ∈ lowShellModes (packet7InitialRadius D) L j)
    {f : ℕ} {dirs : Fin f → List (Fin 2)}
    (trim : NativePositionTrim f (0 : Fin 2).val dirs) (geometry : NativePositionTrimGeometry)
    (β : Fin f → Bool × Bool) (ζ : ℂ)
    (V : VectorMeasure ((Fin f ⊕ Fin (0 : Fin 2).val) → ℝ × ℝ) ℂ) :
    let c := packet7InitialRadius D
    let s := c/2
    let T := s*L
    let Q := packet7C3Parameters D
    let a : ℂ := ((Real.sqrt (s^3 * Q.sqrtDisc))⁻¹ : ℝ)
    let l : NativePositionLocalLabel 0 :=
      .inl (nativePositionLocalPairColors (decide (w = 1)), axis.map fun i => (1, i))
    nativePositionContactAtomRead trim c L T a geometry β ζ
      (nativePositionQuadraticMeshRead c L w axis) V =
      (if axis.isSome then (Q.sqrtDisc : ℂ) * Complex.I else ((s * Q.sqrtDisc : ℝ) : ℂ)) *
        nativePositionContactAmplitude trim geometry β ζ V l := by
  classical
  intro c s T Q a l
  let χ := decide (w = 1)
  let amp := nativePositionContactAmplitude trim geometry β ζ V
  let K := nativePositionQuadraticMeshRead c L w axis
  have hM : ∀ n ∈ ({(0,0), (0,-1), (-1,0), (-1,-1)} : Finset (ℤ × ℤ)), n ∈ irModes c L :=
    fun n hn => (hMode n hn).1
  unfold nativePositionContactAtomRead
  rw [Finset.sum_eq_single l ?_ (by simp)]
  · have h := nativePositionQuadraticMeshRead_canonicalPairAtom D hL hM w χ axis axis (amp l)
    simp only [χ, eq_self, and_self, ite_true] at h
    exact h
  · intro b _ hb
    rcases b with ⟨γ, u⟩ | γ
    · let b : NativePositionLocalLabel 0 := .inl (γ, u)
      change K (nativeSuccessorPairedJetWord c L T a γ (nativePositionQuadraticContactDirs u)
        (VectorMeasure.dirac (0 : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) (amp b))) = 0
      have hZero (h : amp b = 0) :
          K (nativeSuccessorPairedJetWord c L T a γ (nativePositionQuadraticContactDirs u)
            (VectorMeasure.dirac (0 : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) (amp b))) = 0 := by
        rw [h, nativePositionQuadraticMeshRead_pairAtom c L T w axis hM a]
        exact mul_zero _
      by_cases hF : γ 0 = (χ, true) ∧ γ 1 = (χ, false)
      · have hγ : γ = nativePositionLocalPairColors χ := by
          funext i
          fin_cases i
          · exact hF.1
          · exact hF.2
        subst γ
        have hCanonical (contact : Option (Fin 2)) (hu : u = contact.map fun i => (1, i)) :
            K (nativeSuccessorPairedJetWord c L T a (nativePositionLocalPairColors χ)
              (nativePositionQuadraticContactDirs u)
              (VectorMeasure.dirac (0 : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) (amp b))) = 0 := by
          have hne : axis ≠ contact := by
            intro he
            apply hb
            change (.inl (nativePositionLocalPairColors χ, u) : NativePositionLocalLabel 0) =
              .inl (nativePositionLocalPairColors χ, axis.map (fun i => (1, i)))
            rw [hu, he]
          rw [hu]
          have h := nativePositionQuadraticMeshRead_canonicalPairAtom D hL hM w χ axis contact (amp b)
          simp only [χ, eq_self, true_and, ite_eq_right hne, zero_mul] at h
          exact h
        rcases u with _ | ⟨k, i⟩
        · exact hCanonical none rfl
        · fin_cases k
          · apply hZero
            exact nativePositionContactAmplitude_inl_eq_zero_of_guard trim geometry β ζ V _ _
              (Or.inr (Or.inl (by simp [nativePositionQuadraticContactDirs])))
          · exact hCanonical (some i) rfl
      · by_cases hR : γ 0 = (χ, false) ∧ γ 1 = (χ, true)
        · apply hZero
          exact nativePositionContactAmplitude_inl_eq_zero_of_guard trim geometry β ζ V _ _
            (Or.inl (by rw [hR.1, hR.2]; cases χ <;> decide))
        · exact nativePositionQuadraticMeshRead_pairAtom_eq_zero_of_colors D hL hM w axis γ
            hF hR (nativePositionQuadraticContactDirs u) (amp b)
    · exact nativePositionQuadraticMeshRead_pairedJetWord_eq_zero_of_degree_ne c L T j w axis
        hMode (by show (4 : ℕ) ≠ 2; decide) _ _ _ _

end TiltedIsing.Impl.Reference.Packet7R1

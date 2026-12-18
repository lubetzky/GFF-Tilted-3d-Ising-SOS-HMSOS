-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W4MarkedConservedHalf
import TiltedIsing.Impl.Reference.PlaneTrimLabel
import Mathlib.Tactic

/-! # The sector-one plane rows of degree two vanish at zero quasi-momentum

Every row of the first plane successor in sector one and of degree two is either a trimmed row,
whose derivative order is at least one (`NativePositionTrim.irrelevant` with `m = 1`), or a
prescribed marked contact, which is zero in the marked signed-sum identity.  A plane label term of
degree two with a derivative vanishes at zero quasi-momentum, because the derivative factor is a
linear form in the retained momentum.  Hence the label sum of the degree-two sector-one rows
vanishes at zero quasi-momentum (and every label word). -/

@[expose] public section

open Filter MeasureTheory
open scoped BigOperators Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG GMT20Parameters
  TiltedIsing.Impl.Grassmann TwoBlock TiltedIsing.Impl.RG.Weak51

/-- A plane label term of degree `N` whose label carries a derivative vanishes at zero
quasi-momentum. -/
theorem planeLabelTerm_eq_zero_of_zero_momentum (D : AdaptedInfraredCutoffData) {I : Type*}
    (deg : I → ℕ) (col : ∀ l, Fin (deg l) → Bool × Bool) (dirs : ∀ l, Fin (deg l) → List (Fin 2))
    (U : ∀ l, VectorMeasure ((Fin (deg l) ⊕ Fin 0) → ℝ × ℝ) ℂ) (N : ℕ) (l : I)
    (hJ : deg l = N → 1 ≤ ∑ x, (dirs l x).length) (β : Fin N → Fin 4) :
    planeLabelTerm D deg col dirs U N l β (fun _ => 0) = 0 := by
  have : IsFiniteMeasure (U l).variation := complexMeasure_isFiniteMeasure_variation _
  have h := norm_planeLabelTerm_le D deg col dirs U N l β (fun _ => 0) (R := 0) le_rfl
    (fun i => by simp [momentumNorm])
  by_cases hd : deg l = N
  · have hz : (0 : ℝ) ^ (∑ x, (dirs l x).length) = 0 :=
      zero_pow (by have := hJ hd; omega)
    simp only [hd, ite_true, mul_zero] at h
    rw [hz, zero_mul, mul_zero] at h
    exact norm_le_zero_iff.mp h
  · unfold planeLabelTerm
    simp [hd]

/-- Every sector-one shell label of degree two other than a contact carries a derivative. -/
theorem nativePositionShellWordLabels_marked_jet_pos
    {I C : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (contacts : NativePositionWordLabels C) (l : NativePositionShellLabel labels (C := C) 1)
    (hc : ∀ i, l ≠ .contact i)
    (hdeg : (nativePositionShellWordLabels labels contacts).degree 1 l = 2) :
    1 ≤ ∑ x, ((nativePositionShellWordLabels labels contacts).directions 1 l x).length := by
  cases l with
  | carry i b =>
    have h := NativePositionTrim.irrelevant (nativePositionCarryTrim labels i) b
    change labels.degree 1 i = 2 at hdeg
    have e : (labels.degree 1 i) / 2 = 1 := by omega
    rw [e] at h
    change 3 ≤ 1 + (ordinaryJetOrder _ + 1) at h
    unfold ordinaryJetOrder at h
    change 1 ≤ ∑ x, (((nativePositionCarryTrim labels i).directions b) x).length
    omega
  | wick r p K contracted b =>
    have h := NativePositionTrim.irrelevant (K.trim (fun i => labels.directions _ (p i))
      (nativePositionSourceDegree_le 1)) b
    change K.degree = 2 at hdeg
    have e : K.degree / 2 = 1 := by omega
    rw [e] at h
    change 3 ≤ 1 + (ordinaryJetOrder _ + 1) at h
    unfold ordinaryJetOrder at h
    change 1 ≤ ∑ x, (((K.trim (fun i => labels.directions _ (p i))
      (nativePositionSourceDegree_le 1)).directions b) x).length
    omega
  | contact i => exact absurd rfl (hc i)

/-- The sector-one contact rows of the plane shell with vanishing prescribed marked contacts are
zero. -/
theorem nativePositionShellRowsP_marked_contact_eq_zero
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I) (D : AdaptedInfraredCutoffData)
    (g : ℂ) (j : ℕ) (W : NativePositionWords labels)
    (pc : ∀ m, NativePositionLocalLabel m → ℂ) (hpc : ∀ i, pc 1 i = 0)
    (i : NativePositionLocalLabel 1) :
    nativePositionShellRowsP labels nativePositionLocalWordLabels D g j W pc 1
      (.contact i) = 0 := by
  change VectorMeasure.dirac 0 (pc 1 i) = 0
  rw [hpc i]
  ext s hs
  by_cases h : (0 : (Fin (nativePositionLocalWordLabels.degree 1 i) ⊕ Fin 1) → ℝ × ℝ) ∈ s
  · rw [VectorMeasure.dirac_apply_of_mem hs h]; rfl
  · rw [VectorMeasure.dirac_apply_of_notMem h]; rfl

/-- Every sector-one row of degree two of the plane shell with vanishing prescribed marked
contacts either carries a derivative or is zero, after scaling by a constant. -/
theorem nativePositionShellRowsP_marked_jet_or_zero
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I) (D : AdaptedInfraredCutoffData)
    (g : ℂ) (j : ℕ) (W : NativePositionWords labels) (c : ℂ)
    (pc : ∀ m, NativePositionLocalLabel m → ℂ) (hpc : ∀ i, pc 1 i = 0)
    (l : NativePositionShellLabel labels (C := NativePositionLocalLabel) 1)
    (hdeg : (nativePositionShellWordLabels labels nativePositionLocalWordLabels).degree 1 l = 2) :
    1 ≤ ordinaryJetOrder
        ((nativePositionShellWordLabels labels nativePositionLocalWordLabels).directions 1 l) ∨
      c • nativePositionShellRowsP labels nativePositionLocalWordLabels D g j W pc 1 l = 0 := by
  by_cases hc : ∀ i, l ≠ .contact i
  · exact Or.inl (nativePositionShellWordLabels_marked_jet_pos labels _ l hc hdeg)
  · push Not at hc
    obtain ⟨i, rfl⟩ := hc
    exact Or.inr (by rw [nativePositionShellRowsP_marked_contact_eq_zero labels D g j W pc hpc i,
      smul_zero])

/-- **Fact (i), generic form.**  If every sector-one row of degree two carries a derivative or is
zero, the plane label terms of degree two of the pushed-forward sector-one rows sum to zero at zero
quasi-momentum, for every label word. -/
theorem firstShellMarked_planeRows_hasSum_zero_momentum
    (B : Σ I : Fin 2 → Type, NativePositionWordLabels I) (G : AdaptedInfraredCutoffData)
    (V : NativePositionWords (nativePositionTrackLabels B 1).2) (φ : ℂ) {n : ℕ} (hn : n = 0)
    (hV : ∀ l, (nativePositionTrackLabels B 1).2.degree 1 l = 2 →
      1 ≤ ordinaryJetOrder ((nativePositionTrackLabels B 1).2.directions 1 l) ∨ V 1 l = 0)
    (α : Fin (n + 2) → Fin 4) :
    HasSum (fun l => φ *
        planeLabelTerm G (fun l => (nativePositionTrackLabels B 1).2.degree 1 l)
          (fun l => (nativePositionTrackLabels B 1).2.colors 1 l)
          (fun l => (nativePositionTrackLabels B 1).2.directions 1 l)
          (fun l => (V 1 l).map
            (fermionRestrict ((nativePositionTrackLabels B 1).2.degree 1 l) 1))
          (n + 2) l α (fun _ => 0)) 0 := by
  subst hn
  have hz : ∀ l, planeLabelTerm G (fun l => (nativePositionTrackLabels B 1).2.degree 1 l)
      (fun l => (nativePositionTrackLabels B 1).2.colors 1 l)
      (fun l => (nativePositionTrackLabels B 1).2.directions 1 l)
      (fun l => (V 1 l).map
        (fermionRestrict ((nativePositionTrackLabels B 1).2.degree 1 l) 1))
      (0 + 2) l α (fun _ => 0) = 0 := by
    intro l
    by_cases hd : (nativePositionTrackLabels B 1).2.degree 1 l = 0 + 2
    · rcases hV l hd with hJ | hz
      · exact planeLabelTerm_eq_zero_of_zero_momentum G _ _ _ _ _ l (fun _ => hJ) α
      · refine planeLabelTerm_of_zero G _ _ _ _ _ l ?_ α _
        rw [hz]
        ext s hs
        simp
    · unfold planeLabelTerm
      simp [hd]
  simp only [hz, mul_zero]
  exact hasSum_zero

/-- **Fact (i) for the plane shell rows.**  The plane rows `c • Y` of the first plane successor
of any seed `W` (the form `b₀ • Y` of `Packet7W4SectorOneSignedSums` with `B` the combined base of
the selected chart), with the prescribed marked contacts zero, sum to zero at zero quasi-momentum
and every label word of degree two. -/
theorem packet7W4_markedPlaneRows_hasSum_zero_momentum
    (B : Σ I : Fin 2 → Type, NativePositionWordLabels I)
    (G : AdaptedInfraredCutoffData) (g : ℂ) (c φ : ℂ) {n : ℕ} (hn : n = 0)
    (W : NativePositionWords B.2)
    (pc : ∀ m, NativePositionLocalLabel m → ℂ) (hpc : ∀ i, pc 1 i = 0)
    (α : Fin (n + 2) → Fin 4) :
    let V : NativePositionWords (nativePositionTrackLabels B 1).2 := fun m k =>
      c • nativePositionShellRowsP B.2 nativePositionLocalWordLabels G g 0 W pc m k
    HasSum (fun l => φ *
        planeLabelTerm G (fun l => (nativePositionTrackLabels B 1).2.degree 1 l)
          (fun l => (nativePositionTrackLabels B 1).2.colors 1 l)
          (fun l => (nativePositionTrackLabels B 1).2.directions 1 l)
          (fun l => (V 1 l).map
            (fermionRestrict ((nativePositionTrackLabels B 1).2.degree 1 l) 1))
          (n + 2) l α (fun _ => 0)) 0 := by
  intro V
  refine firstShellMarked_planeRows_hasSum_zero_momentum B G V φ hn (fun l hl => ?_) α
  exact nativePositionShellRowsP_marked_jet_or_zero B.2 G g 0 W c pc hpc l hl

end TiltedIsing.Impl.Reference.Packet7R1

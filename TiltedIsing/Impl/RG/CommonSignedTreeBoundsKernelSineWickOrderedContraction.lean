-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickConvergence
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickFixedTrimRows
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickTrimTransport
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelWickNormalization

import TiltedIsing.Impl.RG.JetKernelOneStepMaskedRows
import TiltedIsing.Impl.RG.JetKernelOneStepContraction
import Mathlib.Tactic

/-! # Signed reconstruction from the actual complete-label coefficients -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped BigOperators

/-- The actual ordered Wick coefficient is the finite sum of its
complete-label coefficients over the contracted labels. Each input
term has a unique such label, even when its lattice sites coincide. -/
theorem wickSineCompleteCoefficient_sum_eq_of_summable
    {p : Fin 2 → ℝ × ℝ} {r q n : ℕ}
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + (n + 1)))
    (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
    (g : JetKernelOneStepPairingData p) (s : ℝ)
    (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
    (K : Fin (r + 1) → JetKernel p) (α : Fin (n + 1) → JetLeg) (x : RGAnchoredPositionTuple n) :
    let z (u : Fin (q + q) → JetLeg × Pt) := jetKernelOneStepOccurrences u α x.val
    let A u := wickSineCompleteRow d h g s mask K (z u)
    Summable A →
    (∑ a : Fin (q + q) → JetLeg, wickSineCompleteCoefficient d h g s mask K (Fin.append a α) x) =
      ∑' u, A u := by
  intro z A hA
  let label (u : Fin (q + q) → JetLeg × Pt) := fun i => (u i).1
  let F a u := if label u = a then A u else 0
  have hF (a : Fin (q + q) → JetLeg) : Summable (F a) := by
    let S : Set (Fin (q + q) → JetLeg × Pt) := {u | label u = a}
    refine (hA.indicator S).congr ?_
    intro u
    dsimp only [F, Set.indicator, S, Set.mem_ofPred_eq]
    split_ifs <;> rfl
  have hC a : wickSineCompleteCoefficient d h g s mask K (Fin.append a α) x = ∑' u, F a u := by
    unfold wickSineCompleteCoefficient
    simp only [Function.comp_def, Fin.append_right]
    apply tsum_congr
    intro u
    have he : (fun i => (z u i).1) = Fin.append (label u) α := by
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
        simp only [z, jetKernelOneStepOccurrences, Fin.append_left, Fin.append_right, label]
    have hi : (fun i => (z u i).1) = Fin.append a α ↔ label u = a := by
      rw [he]
      constructor
      · intro he
        funext i
        simpa only [Fin.append_left] using congrFun he (Fin.castAdd (n + 1) i)
      · intro he
        rw [he]
    change (if (fun i => (z u i).1) = Fin.append a α then A u else 0) = F a u
    simp only [hi, F]
  simp_rw [hC]
  rw [← Summable.tsum_finsetSum (fun a _ => hF a)]
  apply tsum_congr
  intro u
  simp only [F, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private theorem wickSineCompleteRow_fixedExternal_summable_of_finiteAt
    {p : Fin 2 → ℝ × ℝ} {r q n : ℕ}
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + (n + 1)))
    {g : JetKernelOneStepPairingData p} {κ η b s c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl g κ s c₁ cΓ)
    (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
    (K : Fin (r + 1) → JetKernel p)
    (hη : 0 ≤ η) (hb : 0 < b) (hK : ∀ i, (K i).FiniteAt η b s)
    (hdeg : ∀ i, 2 ≤ (d.words i).length)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (d.words i).length)
    (hpin : (d.words root).get (pivot root) = Fin.natAdd (q + q) (0 : Fin (n + 1)))
    (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
    (α : Fin (n + 1) → JetLeg) (x : RGAnchoredPositionTuple n) :
    Summable (fun z => wickSineCompleteRow d h g s mask K (jetKernelOneStepOccurrences z α x.val)) := by
  let i (z : Fin (q + q) → JetLeg × Pt) := jetKernelOneStepOccurrences z α x.val
  let Z := {z : Fin (q + q + (n + 1)) → JetLeg × Pt //
    (z ((d.words root).get (pivot root))).2 = 0}
  let I (z : Fin (q + q) → JetLeg × Pt) : Z :=
    ⟨i z, by
      rw [hpin]
      change (Fin.append z (fun j => (α j, x.val j)) (Fin.natAdd (q + q) (0 : Fin (n + 1)))).2 = 0
      rw [Fin.append_right]
      exact x.property⟩
  have hI : Function.Injective I := by
    intro z z' hh
    funext j
    have he := congrArg (fun u : Z => u.val (Fin.castAdd (n + 1) j)) hh
    simpa only [I, i, jetKernelOneStepOccurrences, Fin.append_left] using he
  have hh := wickSineCompleteRow_summable_of_finiteAt d h S mask K hη hb hK hdeg root pivot hpin
  change Summable (fun z : Fin (q + q) → JetLeg × Pt =>
    wickSineCompleteRow d h g s mask K (I z).val)
  exact hh.comp_injective (i := I) hI

/-- Reassemble the actual signed, field-factorial-normalized one-step
operator from all selected histories and their complete-label
coefficients, before the exterior average. Powers of the input scale
are placed on the retained jets on the left. -/
theorem contraction_eq_sum_sineCompleteCoefficient_of_finiteAt
    {p : Fin 2 → ℝ × ℝ} {r q n : ℕ}
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + (n + 1)))
    {g : JetKernelOneStepPairingData p} {κ η b s c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl g κ s c₁ cΓ)
    (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
    (K : Fin (r + 1) → JetKernel p)
    (hη : 0 ≤ η) (hb : 0 < b) (hK : ∀ i, (K i).FiniteAt η b s)
    (hdeg : ∀ i, 2 ≤ (d.words i).length) (heven : ∀ i, Even (d.words i).length)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (d.words i).length)
    (hpin : (d.words root).get (pivot root) = Fin.natAdd (q + q) (0 : Fin (n + 1)))
    (α : Fin (n + 1) → JetLeg) (x : RGAnchoredPositionTuple n) :
    (s : ℂ) ^ jetWordOrder α *
        jetKernelOneStepNormalizedContraction d g.value (jetKernelOneStepMaskedInput d mask K) α x.val =
      jetKernelOneStepDatumNormalization d *
        ∑ h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex,
          ∑ a : Fin (q + q) → JetLeg,
            wickSineCompleteCoefficient d h g s mask K (Fin.append a α) x := by
  let gs := jetKernelOneStepJetPairing s g.value
  let M := jetKernelOneStepMaskedInput d mask (fun i => (K i).rescaleJets s)
  let i (z : Fin (q + q) → JetLeg × Pt) := jetKernelOneStepOccurrences z α x.val
  have hA h := wickSineCompleteRow_fixedExternal_summable_of_finiteAt d S mask K hη hb hK hdeg root pivot hpin h α x
  have he (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
      (z : Fin (q + q) → JetLeg × Pt) :
      wickSineCompleteRow d h g s mask K (i z) =
        jetKernelOneStepInputProduct d M (i z) *
          renormalizedVertexBBFChannel d (jetKernelOneStepCovariance gs z) h.1.val h.2.val := by
    rw [wickSineCompleteRow]
    simp only [i, jetKernelOneStepOccurrences, Fin.append_left, gs, M]
    rfl
  have ht := jetKernelOneStep_masked_jet_transport d heven mask K g.value s S.scale_pos α x.val
  rw [← ht]
  unfold jetKernelOneStepNormalizedContraction
  apply congrArg (jetKernelOneStepDatumNormalization d * ·)
  change jetKernelOneStepContraction d gs M α x.val = _
  have hf (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex) :
      Summable (fun z => ‖jetKernelOneStepInputProduct d M (i z) *
        renormalizedVertexBBFChannel d (jetKernelOneStepCovariance gs z) h.1.val h.2.val‖) := by
    simp_rw [← he]
    exact (hA h).norm
  rw [contraction_eq_sum_wickHistory_of_summable d heven gs M α x.val hf]
  apply Finset.sum_congr rfl
  intro h _
  calc
    _ = ∑' z, wickSineCompleteRow d h g s mask K (i z) := tsum_congr (fun z => (he h z).symm)
    _ = _ := (wickSineCompleteCoefficient_sum_eq_of_summable d h g s mask K α x (hA h)).symm

end TiltedIsing.Impl.RG.Packet3

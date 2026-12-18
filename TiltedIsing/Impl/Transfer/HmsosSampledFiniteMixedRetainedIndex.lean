-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedAlignedChoice
public import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedRetainedTerms
public import TiltedIsing.Impl.RG.JetKernelOneStepCanonicalEnumeration

/-! # Finite indexing of the retained canonical Wick data -/

public section

namespace TiltedIsing.Impl.Transfer

open RG
open scoped Classical

private theorem retainedSelection_degree_le {r : ℕ} {f e : Fin r → ℕ}
    (S : JetKernelOneStepSelections f e) (i : Fin r) : e i ≤ f i := by
  simpa only [(S i).property, Fintype.card_fin] using Finset.card_le_univ (S i).val

private noncomputable def canonicalDatumEquiv {r : ℕ} (hr : 0 < r) :
    (Σ f : Fin r → ℕ, Σ e : Fin r → ℕ,
      Σ S : JetKernelOneStepSelections (fun i => f i + 2) e,
        JetKernelOneStepColorFiber f e S) ≃ JetKernelOneStepColorDatum r where
  toFun z := jetKernelOneStepDatumOfFiber hr z.1 z.2.1 z.2.2.1 z.2.2.2
  invFun D := ⟨D.degree, D.retained, D.selection, D.color, D.balanced, D.nonconstant, D.even⟩
  left_inv := by rintro ⟨f, e, S, ⟨b, hb⟩⟩; rfl
  right_inv := by rintro ⟨_, f, e, S, b, hb, hn, he⟩; rfl

/-- The canonical retained sum uses the numbered complete input
degrees, a retained subset at every vertex, and one copy of each
balanced colour pattern at the prescribed output degree
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
abbrev HmsosSampledShellRetainedColorIndex (d r n : ℕ) :=
  Σ k : Fin r → Fin d,
    let f (i : Fin r) := (hmsosSampledShell_completeDegreeEquiv d (k i)).val
    Σ e : {e // e ∈ (Fintype.piFinset (fun i => Finset.range (f i + 3))).filter
        (fun e => (∑ i, e i) = n)},
      Σ S : JetKernelOneStepSelections (fun i => f i + 2) e.val,
        JetKernelOneStepColorFiber f e.val S

noncomputable instance hmsosSampledShellRetainedColorIndexFintype (d r n : ℕ) :
    Fintype (HmsosSampledShellRetainedColorIndex d r n) := by
  unfold HmsosSampledShellRetainedColorIndex
  dsimp only
  infer_instance

/-- The bounded canonical colour data at an outgoing degree have
the same input degree, retained selection and colour indices as
the measured complete-word sum. The output-degree test is the
sum of the retained cardinalities (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
noncomputable def hmsosSampledShell_retainedColorDatumEquiv {r : ℕ}
    (hr : 0 < r) (d n : ℕ) :
    HmsosSampledShellRetainedColorIndex d r n ≃
      {D : JetKernelOneStepColorDatum r // (∀ i, D.degree i + 2 ≤ 2 * d) ∧ D.external = n} := by
  let P (f : Fin r → ℕ) := ∀ i, Even (f i + 2) ∧ f i + 2 ≤ 2 * d
  let C (f e : Fin r → ℕ) :=
    Σ S : JetKernelOneStepSelections (fun i => f i + 2) e, JetKernelOneStepColorFiber f e S
  let Q (e : Fin r → ℕ) := (∑ i, e i) = n
  let eDeg : (Fin r → Fin d) ≃ {f // P f} :=
    (Equiv.piCongrRight (fun _ : Fin r => hmsosSampledShell_completeDegreeEquiv d)).trans
      Equiv.subtypePiEquivPi.symm
  let eRet (f : Fin r → ℕ) :
      (Σ e : {e // e ∈ (Fintype.piFinset (fun i => Finset.range (f i + 3))).filter Q}, C f e.val) ≃
        {z : Σ e, C f e // Q z.1} :=
    { toFun := fun z => ⟨⟨z.1.val, z.2⟩, (Finset.mem_filter.mp z.1.property).2⟩
      invFun := fun z =>
        ⟨⟨z.val.1, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun i =>
          Finset.mem_range.mpr (Nat.lt_succ_of_le (retainedSelection_degree_le z.val.2.1 i))),
          z.property⟩⟩, z.val.2⟩
      left_inv := by rintro ⟨⟨e, he⟩, z⟩; rfl
      right_inv := by rintro ⟨⟨e, z⟩, he⟩; rfl }
  let eSplit : (Σ f : {f // P f}, {z : Σ e, C f.val e // Q z.1}) ≃
      {v : Σ f : Fin r → ℕ, Σ e, C f e // P v.1 ∧ Q v.2.1} :=
    { toFun := fun z => ⟨⟨z.1.val, z.2.val⟩, z.1.property, z.2.property⟩
      invFun := fun z => ⟨⟨z.val.1, z.property.1⟩, ⟨z.val.2, z.property.2⟩⟩
      left_inv := by rintro ⟨⟨f, hf⟩, ⟨z, hz⟩⟩; rfl
      right_inv := by rintro ⟨⟨f, z⟩, hf, hz⟩; rfl }
  let eData := canonicalDatumEquiv hr
  refine (Equiv.sigmaCongr eDeg (fun k => eRet (eDeg k).val)).trans
    (eSplit.trans (eData.subtypeEquiv ?_))
  intro v
  have he := (eData v).external_eq
  constructor
  · rintro ⟨h, hQ⟩
    exact ⟨fun i => (h i).2, he.trans hQ⟩
  · rintro ⟨h, hQ⟩
    exact ⟨fun i => ⟨(eData v).even i, h i⟩, he.symm.trans hQ⟩

/-- The decoding preserves the complete word, retained subsets, and
colour assignment of the finite index. -/
theorem hmsosSampledShell_retainedColorDatumEquiv_apply {r : ℕ} (hr : 0 < r) (d n : ℕ)
    (z : HmsosSampledShellRetainedColorIndex d r n) :
    (hmsosSampledShell_retainedColorDatumEquiv hr d n z).val =
      jetKernelOneStepDatumOfFiber hr (fun i => (hmsosSampledShell_completeDegreeEquiv d (z.1 i)).val)
        z.2.1.val z.2.2.1 z.2.2.2 :=
  Eq.refl _

/-- The branch order of the degree-restricted planar kernel is a
finite sum over the same complete degrees and canonical retained
selection indices as the measured order (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_planarRawBranchOrder_retainedIndex
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (V : SourceRGRawKernel)
    (d r n : ℕ) (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    let E := hmsosSampledShell_retainedColorDatumEquiv (r := r + 2) (by omega) d n
    hmsosSampledShell_planarRawOrder g (hmsosSampledShell_degreeRestrictedRaw d V)
        (r + 1) n α x =
      ∑ c : HmsosSampledShellRetainedColorIndex d (r + 2) n,
        ((r + 2).factorial : ℂ)⁻¹ *
          sourceRGRawColorContraction g (r + 2) (E c).val (fun _ => V) n α x := by
  intro E
  let F (c : {D : JetKernelOneStepColorDatum (r + 2) //
      (∀ i, D.degree i + 2 ≤ 2 * d) ∧ D.external = n}) :=
    ((r + 2).factorial : ℂ)⁻¹ * sourceRGRawColorContraction g (r + 2) c.val (fun _ => V) n α x
  calc
    _ = ∑' c, F c := hmsosSampledShell_planarRawBranchOrder_degreeRestricted g V d r n α x
    _ = ∑' c, F (E c) := (E.tsum_eq F).symm
    _ = _ := tsum_fintype _

/-- The signed retained planar branch order uses one common index for
the sourced and ordinary inputs (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_planarRawBranchOrder_difference_retainedIndex
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (V W : SourceRGRawKernel)
    (d r n : ℕ) (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    let E := hmsosSampledShell_retainedColorDatumEquiv (r := r + 2) (by omega) d n
    hmsosSampledShell_planarRawOrder g (hmsosSampledShell_degreeRestrictedRaw d V)
        (r + 1) n α x -
      hmsosSampledShell_planarRawOrder g (hmsosSampledShell_degreeRestrictedRaw d W)
        (r + 1) n α x =
      ∑ c : HmsosSampledShellRetainedColorIndex d (r + 2) n,
        ((r + 2).factorial : ℂ)⁻¹ *
          (sourceRGRawColorContraction g (r + 2) (E c).val (fun _ => V) n α x -
            sourceRGRawColorContraction g (r + 2) (E c).val (fun _ => W) n α x) := by
  intro E
  rw [hmsosSampledShell_planarRawBranchOrder_retainedIndex g V d r n α x,
    hmsosSampledShell_planarRawBranchOrder_retainedIndex g W d r n α x,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr (Eq.refl _) fun _ _ => (mul_sub _ _ _).symm

end TiltedIsing.Impl.Transfer

end

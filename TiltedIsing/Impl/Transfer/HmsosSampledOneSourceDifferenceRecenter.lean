-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceDifferenceStep
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceLocalProjection
import Mathlib.Tactic

/-! # Centering the physical source difference without changing its sums -/

public section

namespace TiltedIsing.Impl.RG

/-- Translate all fermion positions by the same fixed marked origin. -/
@[expose] def sourceRGRawRecenter (u : ℤ × ℤ) (U : SourceRGRawKernel) : SourceRGRawKernel :=
  fun n α x => U n α (fun l => x l + u)

/-- The coefficient equivalence sending absolute positions to relative ones. -/
@[expose] def hmsosSampledSourceRelativeCoefficient (u : ℤ × ℤ) :
    HmsosSampledSourceCoefficient ≃ HmsosSampledSourceCoefficient :=
  Equiv.sigmaCongrRight (fun n => (Equiv.refl (Fin n → JetLeg)).prodCongr
    (Equiv.subRight (fun _ : Fin n => u)))

private theorem hmsosSampledSourceRelativeCoefficient_apply
    (u : ℤ × ℤ) (i : HmsosSampledSourceCoefficient) :
    hmsosSampledSourceRelativeCoefficient u i = ⟨i.1, i.2.1, fun l => i.2.2 l - u⟩ :=
  Eq.refl _

private theorem hmsosSampledSourceRelativeCoefficient_fst
    (u : ℤ × ℤ) (i : HmsosSampledSourceCoefficient) :
    (hmsosSampledSourceRelativeCoefficient u i).1 = i.1 := by
  have h := congrArg (fun j : HmsosSampledSourceCoefficient => j.1)
    (hmsosSampledSourceRelativeCoefficient_apply u i)
  exact h

private theorem hmsosSampledSourceDiscWeight_def (κ ρ s : ℝ) (u : ℤ × ℤ)
    (i : HmsosSampledSourceCoefficient) :
    hmsosSampledSourceDiscWeight κ ρ s u i =
      ((ρ * Real.sqrt s) ^ i.1 / i.1.factorial) * s ^ jetWordOrder i.2.1 *
        sourceAnchoredAreaWeight κ s u i.2.2 :=
  Eq.refl _

private theorem sourceAnchoredAreaWeight_relative (κ s : ℝ) (u : ℤ × ℤ)
    {n : ℕ} (x : Fin n → ℤ × ℤ) :
    sourceAnchoredAreaWeight κ s u x =
      sourceAnchoredAreaWeight κ s 0 (fun l => x l - u) := by
  let y : Fin (n + 1) → ℤ × ℤ := Fin.cons 0 (fun l => x l - u)
  have he : Fin.cons u x = fun l => y l + u := by
    funext l
    refine Fin.cases ?_ (fun j => ?_) l
    · simpa only [y, Fin.cons_zero] using (zero_add u).symm
    · simpa only [y, Fin.cons_succ] using (sub_add_cancel (x j) u).symm
  have hd : jetPositionDiameter (Fin.cons u x) = jetPositionDiameter y :=
    (congrArg jetPositionDiameter he).trans (jetPositionDiameter_translate y u)
  simpa only [sourceAnchoredAreaWeight, jetPositionWeight, y] using
    congrArg (fun d : NNReal => (s ^ 2)⁻¹ * Real.exp (κ * Real.sqrt (s * d))) hd

/-- Translating the tuples and their fixed marked site together preserves
the absolute value weight (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]). -/
theorem hmsosSampledSourceDiscWeight_relativeCoefficient (κ ρ s : ℝ) (u : ℤ × ℤ)
    (i : HmsosSampledSourceCoefficient) :
    hmsosSampledSourceDiscWeight κ ρ s u i =
      hmsosSampledSourceDiscWeight κ ρ s 0 (hmsosSampledSourceRelativeCoefficient u i) := by
  let j : HmsosSampledSourceCoefficient := ⟨i.1, i.2.1, fun l => i.2.2 l - u⟩
  calc
    _ = ((ρ * Real.sqrt s) ^ i.1 / i.1.factorial) * s ^ jetWordOrder i.2.1 *
        sourceAnchoredAreaWeight κ s u i.2.2 := hmsosSampledSourceDiscWeight_def κ ρ s u i
    _ = ((ρ * Real.sqrt s) ^ i.1 / i.1.factorial) * s ^ jetWordOrder i.2.1 *
        sourceAnchoredAreaWeight κ s 0 (fun l => i.2.2 l - u) :=
      congrArg (((ρ * Real.sqrt s) ^ i.1 / i.1.factorial) * s ^ jetWordOrder i.2.1 * ·)
        (sourceAnchoredAreaWeight_relative κ s u i.2.2)
    _ = hmsosSampledSourceDiscWeight κ ρ s 0 j := (hmsosSampledSourceDiscWeight_def κ ρ s 0 j).symm
    _ = _ := congrArg (hmsosSampledSourceDiscWeight κ ρ s 0)
      (hmsosSampledSourceRelativeCoefficient_apply u i).symm

private theorem sourceRGRawRecenter_relativeCoefficient
    (u : ℤ × ℤ) (G : SourceRGRawKernel) (i : HmsosSampledSourceCoefficient) :
    let e := hmsosSampledSourceRelativeCoefficient u
    sourceRGRawRecenter u G (e i).1 (e i).2.1 (e i).2.2 = G i.1 i.2.1 i.2.2 := by
  let eval (j : HmsosSampledSourceCoefficient) := sourceRGRawRecenter u G j.1 j.2.1 j.2.2
  exact (congrArg eval (hmsosSampledSourceRelativeCoefficient_apply u i)).trans
    (congrArg (G i.1 i.2.1) (funext fun l => sub_add_cancel (i.2.2 l) u))

/-- The physical value envelope and the centered one have the same
weighted coefficient mass at the fixed marked site (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]). -/
theorem HmsosSampledSourceValueEnvelope.recenter
    {G : ℂ → SourceRGRawKernel} {R κ ρ s : ℝ} {u : ℤ × ℤ}
    (h : HmsosSampledSourceValueEnvelope G R (hmsosSampledSourceDiscWeight κ ρ s u)) :
    HmsosSampledSourceValueEnvelope (fun t => sourceRGRawRecenter u (G t)) R
      (hmsosSampledSourceDiscWeight κ ρ s 0) := by
  obtain ⟨A, hA, hS, hG⟩ := h
  let e := hmsosSampledSourceRelativeCoefficient u
  refine ⟨A ∘ e.symm, fun i => hA (e.symm i), ?_, ?_⟩
  · refine (e.symm.summable_iff.mpr hS).congr fun i => ?_
    exact congrArg (· * A (e.symm i))
      ((hmsosSampledSourceDiscWeight_relativeCoefficient κ ρ s u (e.symm i)).trans
        (congrArg (hmsosSampledSourceDiscWeight κ ρ s 0) (e.apply_symm_apply i)))
  · intro i t ht
    let eval (j : HmsosSampledSourceCoefficient) := sourceRGRawRecenter u (G t) j.1 j.2.1 j.2.2
    have he := (congrArg eval (e.apply_symm_apply i)).symm.trans
      (sourceRGRawRecenter_relativeCoefficient u (G t) (e.symm i))
    exact (congrArg norm he).le.trans (hG (e.symm i) t ht)

/-- Replace a signed family and its derivative by coefficientwise
equal families, preserving the positive majorant. -/
def HmsosSampledSourceDifferenceMass.congr
    {I : Type*} {R : ℝ} {f g : I → ℂ → ℂ} {df dg : I → ℂ}
    (S : HmsosSampledSourceDifferenceMass R f df) (h : f = g) (hd : df = dg) :
    HmsosSampledSourceDifferenceMass R g dg := by
  refine ⟨S.mass, S.nonneg, S.summable, ?_, ?_, ?_⟩
  · exact Eq.mp (congrArg (fun F : I → ℂ → ℂ => Summable fun i => ‖F i 0‖) h) S.base
  · exact Eq.mp (congrArg (fun F : I → ℂ → ℂ =>
      ∀ i t, t ∈ Metric.ball (0 : ℂ) R → ‖F i t - F i 0‖ ≤ S.mass i * ‖t‖) h)
      S.difference_bound
  · exact Eq.mp (congrArg₂ (fun (F : I → ℂ → ℂ) (dF : I → ℂ) =>
      ∀ i, HasDerivAt (F i) (dF i) 0) h hd) S.derivative

/-- Transport keeps the original positive majorant. -/
@[simp] theorem HmsosSampledSourceDifferenceMass.congr_mass
    {I : Type*} {R : ℝ} {f g : I → ℂ → ℂ} {df dg : I → ℂ}
    (S : HmsosSampledSourceDifferenceMass R f df) (h : f = g) (hd : df = dg) :
    (S.congr h hd).mass = S.mass :=
  Eq.refl S.mass

private theorem sourceRGRawColorContraction_relativeCoefficient
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (u : ℤ × ℤ)
    {r : ℕ} (d : JetKernelOneStepColorDatum r) (K : Fin r → SourceRGRawKernel)
    (i : HmsosSampledSourceCoefficient) :
    let e := hmsosSampledSourceRelativeCoefficient u
    sourceRGRawColorContraction g r d (fun l => sourceRGRawRecenter u (K l))
      (e i).1 (e i).2.1 (e i).2.2 =
    sourceRGRawColorContraction g r d K i.1 i.2.1 i.2.2 := by
  let eval (j : HmsosSampledSourceCoefficient) :=
    sourceRGRawColorContraction g r d (fun l => sourceRGRawRecenter u (K l)) j.1 j.2.1 j.2.2
  have hx : (fun l => i.2.2 l - u + u) = i.2.2 := funext fun l => sub_add_cancel (i.2.2 l) u
  exact (congrArg eval (hmsosSampledSourceRelativeCoefficient_apply u i)).trans
    ((sourceRGRawColorContraction_translate_inputs g d K u i.1 i.2.1
      (fun l => i.2.2 l - u)).symm.trans
      (congrArg (sourceRGRawColorContraction g r d K i.1 i.2.1) hx))

private theorem sourceRGRecenter_update {r : ℕ} (l : Fin r)
    (K U : SourceRGRawKernel) (u : ℤ × ℤ) :
    Function.update (fun _ => sourceRGRawRecenter u K) l (sourceRGRawRecenter u U) =
      (fun v => sourceRGRawRecenter u (Function.update (fun _ => K) l U v)) :=
  (Function.comp_update (sourceRGRawRecenter u) (fun _ => K) l U).symm

private theorem sourceRGRawColorContraction_relativeSelf
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (u : ℤ × ℤ)
    (K : SourceRGRawKernel) (i : HmsosSampledSourceCoefficient) :
    let e := hmsosSampledSourceRelativeCoefficient u
    (fun z : JetKernelOneStepCanonicalSelfIndex =>
      sourceRGRawColorContraction g 1 z.datum (fun _ => sourceRGRawRecenter u K)
        (e i).1 (e i).2.1 (e i).2.2) =
    fun z => sourceRGRawColorContraction g 1 z.datum (fun _ => K) i.1 i.2.1 i.2.2 := by
  exact funext fun z => sourceRGRawColorContraction_relativeCoefficient g u z.datum (fun _ => K) i

private theorem sourceRGRawColorContraction_relativeBranch
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (u : ℤ × ℤ)
    (K : SourceRGRawKernel) (i : HmsosSampledSourceCoefficient) :
    let e := hmsosSampledSourceRelativeCoefficient u
    (fun z : Σ r : ℕ, JetKernelOneStepColorDatum (r + 2) =>
      (Nat.factorial (z.1 + 2) : ℂ)⁻¹ *
        sourceRGRawColorContraction g (z.1 + 2) z.2 (fun _ => sourceRGRawRecenter u K)
          (e i).1 (e i).2.1 (e i).2.2) =
    fun z => (Nat.factorial (z.1 + 2) : ℂ)⁻¹ *
      sourceRGRawColorContraction g (z.1 + 2) z.2 (fun _ => K) i.1 i.2.1 i.2.2 := by
  exact funext fun z => congrArg ((Nat.factorial (z.1 + 2) : ℂ)⁻¹ * ·)
    (sourceRGRawColorContraction_relativeCoefficient g u z.2 (fun _ => K) i)

private theorem sourceRGRawColorContraction_relativeMarkedBranch
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (u : ℤ × ℤ)
    (K U : SourceRGRawKernel) (i : HmsosSampledSourceCoefficient) :
    let e := hmsosSampledSourceRelativeCoefficient u
    (fun z : Σ r : ℕ, JetKernelOneStepColorDatum (r + 2) =>
      (Nat.factorial (z.1 + 2) : ℂ)⁻¹ * ∑ l : Fin (z.1 + 2),
        sourceRGRawColorContraction g (z.1 + 2) z.2
          (Function.update (fun _ => sourceRGRawRecenter u K) l (sourceRGRawRecenter u U))
          (e i).1 (e i).2.1 (e i).2.2) =
    fun z => (Nat.factorial (z.1 + 2) : ℂ)⁻¹ * ∑ l : Fin (z.1 + 2),
      sourceRGRawColorContraction g (z.1 + 2) z.2
        (Function.update (fun _ => K) l U) i.1 i.2.1 i.2.2 := by
  intro e
  apply funext
  intro z
  apply congrArg ((Nat.factorial (z.1 + 2) : ℂ)⁻¹ * ·)
  refine Finset.sum_congr (Eq.refl _) fun l _ => ?_
  have h := congrArg (fun V : Fin (z.1 + 2) → SourceRGRawKernel =>
    sourceRGRawColorContraction g (z.1 + 2) z.2 V (e i).1 (e i).2.1 (e i).2.2)
    (sourceRGRecenter_update l K U u)
  exact h.trans (sourceRGRawColorContraction_relativeCoefficient g u z.2
    (Function.update (fun _ => K) l U) i)

private theorem funext_swap {I J K : Type*} {f g : I → J → K}
    (h : ∀ j, (fun i => f i j) = fun i => g i j) : f = g :=
  funext fun i => funext fun j => congrFun (h j) i

private theorem summable_reindex_weighted_mass {I : Type*} (e : I ≃ I)
    {w w' a a' m m' : I → ℝ}
    (hw : ∀ i, w i = w' (e i)) (ha : ∀ i, a i = a' (e i))
    (hm : ∀ i, m i = m' (e i)) (h : Summable fun i => w' i * a' i * m' i) :
    Summable fun i => w i * a i * m i :=
  (e.summable_iff.mpr h).congr fun i => (congrArg₂ (· * ·)
    (congrArg₂ (· * ·) (hw i) (ha i)) (hm i)).symm

/-- Return the centered difference bound to the physical recursion.
The internal changes of variables preserve every signed datum,
the factorial and the field normalization. The weighted sum on
outgoing positions is reindexed by the marked origin
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem HmsosSampledSourceWeightedDifferenceMass.toPhysical
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
    {G : ℂ → SourceRGRawKernel} {U : SourceRGRawKernel} {R : ℝ}
    {ζ : ℂ} {κ ρ s : ℝ} (u : ℤ × ℤ)
    (B : HmsosSampledSourceWeightedDifferenceMass g
      (fun t => sourceRGRawRecenter u (G t)) (sourceRGRawRecenter u U) R ζ
      (hmsosSampledSourceDiscWeight κ ρ s 0)) :
    Nonempty (HmsosSampledSourceWeightedDifferenceMass g G U R ζ (hmsosSampledSourceDiscWeight κ ρ s u)) := by
  let e := hmsosSampledSourceRelativeCoefficient u
  let S (i : HmsosSampledSourceCoefficient) := (B.self (e i)).congr
    (funext_swap fun t => sourceRGRawColorContraction_relativeSelf g u (G t) i)
    (sourceRGRawColorContraction_relativeSelf g u U i)
  let A (i : HmsosSampledSourceCoefficient) := (B.branch (e i)).congr
    (funext_swap fun t => sourceRGRawColorContraction_relativeBranch g u (G t) i)
    (sourceRGRawColorContraction_relativeMarkedBranch g u (G 0) U i)
  let m (i : HmsosSampledSourceCoefficient) := (∑' l, (S i).mass l) + ∑' l, (A i).mass l
  let m' (i : HmsosSampledSourceCoefficient) :=
    (∑' l, (B.self i).mass l) + ∑' l, (B.branch i).mass l
  have hm (i : HmsosSampledSourceCoefficient) : m i = m' (e i) :=
    congrArg₂ (· + ·)
      (congrArg (fun m : JetKernelOneStepCanonicalSelfIndex → ℝ => ∑' l, m l)
        ((B.self (e i)).congr_mass
          (funext_swap fun t => sourceRGRawColorContraction_relativeSelf g u (G t) i)
          (sourceRGRawColorContraction_relativeSelf g u U i)))
      (congrArg (fun m : (Σ r : ℕ, JetKernelOneStepColorDatum (r + 2)) → ℝ => ∑' l, m l)
        ((B.branch (e i)).congr_mass
          (funext_swap fun t => sourceRGRawColorContraction_relativeBranch g u (G t) i)
          (sourceRGRawColorContraction_relativeMarkedBranch g u (G 0) U i)))
  have hSum := summable_reindex_weighted_mass e
    (a := fun i : HmsosSampledSourceCoefficient => ‖ζ⁻¹‖ ^ (i.1 / 2))
    (a' := fun i : HmsosSampledSourceCoefficient => ‖ζ⁻¹‖ ^ (i.1 / 2))
    (m := m) (m' := m') (hmsosSampledSourceDiscWeight_relativeCoefficient κ ρ s u)
    (fun i => congrArg (fun n : ℕ => ‖ζ⁻¹‖ ^ (n / 2))
      (hmsosSampledSourceRelativeCoefficient_fst u i).symm) hm B.summable
  exact ⟨⟨S, A, hSum⟩⟩

end TiltedIsing.Impl.RG

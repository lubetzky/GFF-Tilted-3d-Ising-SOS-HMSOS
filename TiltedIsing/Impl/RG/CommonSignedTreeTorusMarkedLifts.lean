-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeKernelSource
public import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedChannelLifts
import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellAbsoluteHistory
import Mathlib.Tactic

/-! # Common lifts at one ordered source allocation -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann MeasureTheory Transfer
open scoped BigOperators

private theorem subword_eq_nil_of_not_assigned {r : ℕ} (e : SourceWord)
    (owner : Fin e.length → Fin r) (i : Fin r) (hi : i ∉ Finset.univ.image owner) :
    subword e owner i = [] := by
  unfold subword
  rw [List.filterMap_eq_nil_iff]
  intro x hx
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
  have hj : owner j ≠ i := fun h => hi (Finset.mem_image.mpr ⟨j, Finset.mem_univ _,h⟩)
  simp [hj]

/-- One raw incoming child of `orderedField` or `connectedScalar`,
with the selected color and the physical exterior factorial. The
positions are absolute. The slot owns exactly its assigned subword. -/
@[expose] noncomputable def markedLiftedChild {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (mask : (i : Fin r) → (Fin (a.words i).length → JetLeg) → Prop)
    (τ : Fin 2 → AddChar Pt ℂ) (U : SourceWord → Raw)
    (e : SourceWord) (owner : Fin e.length → Fin r)
    (i : Fin r) (α : Fin (a.words i).length → JetLeg) (x : Fin (a.words i).length → Pt) : ℂ :=
  ((a.words i).length.factorial : ℂ)⁻¹ *
    (∏ j, (if (α j).1.val % 2 = 0 then (τ (infraredLabelFlavor (α j).1))⁻¹
      else τ (infraredLabelFlavor (α j).1)) (x j)) *
    sourceRGRawMaskedInput a mask (fun i => U (subword e owner i)) i α x

private theorem markedLiftedChild_translate_of_unassigned {p : Fin 2 → ℝ × ℝ} {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (mask : (i : Fin r) → (Fin (a.words i).length → JetLeg) → Prop)
    (θ : AddChar Pt ℂ) (V : JetKernel p) (U : SourceWord → Raw) (hV : U [] = V.value)
    (e : SourceWord) (owner : Fin e.length → Fin r)
    (i : Fin r) (hi : i ∉ Finset.univ.image owner)
    (α : Fin (a.words i).length → JetLeg) (x : Fin (a.words i).length → Pt) (t : Pt) :
    let τ := finiteVolumeBBFFlavorTwist p θ
    markedLiftedChild a mask τ U e owner i α (fun j => x j + t) =
      markedLiftedChild a mask τ U e owner i α x := by
  intro τ
  simp only [markedLiftedChild, sourceRGRawMaskedInput, subword_eq_nil_of_not_assigned e owner i hi, hV]
  split_ifs with hm
  · by_cases hbal : InfraredBalancedLabels (fun j => (α j).1)
    · have hh := finiteVolumeBBF_gaugedBulkInput_translate V θ α hbal x t
      dsimp only at hh
      change V.value _ α (fun j => x j + t) * _ = V.value _ α x * _ at hh
      rw [mul_assoc, mul_assoc]
      apply congrArg (((a.words i).length.factorial : ℂ)⁻¹ * ·)
      rw [mul_comm _ (V.value _ α (fun j => x j + t)), mul_comm _ (V.value _ α x)]
      exact hh
    · have hz := V.support _ α (fun h => hbal h.2.2)
      rw [hz, hz, mul_zero, mul_zero]
  · simp only [mul_zero]

/-- The signed channel of an actual ordered raw source allocation has
a single common lift sum, including when both source occurrences are
the same edge and when no external field is retained. Pin the child
owning the first source. The incoming coefficients are the sums of
the selected endpoint fibres, and the connected and source allocation
factorials are both retained. -/
theorem markedAllocation_channel_sub_planar_hasSum_of_summable
    {p : Fin 2 → ℝ × ℝ} (Γ : AddSubgroup Pt) [Fintype (Pt ⧸ Γ)]
    (θ : AddChar Pt ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    (D : AdaptedInfraredCutoffData) (k : ℕ) (κ c₁ cΓ cGram : ℝ)
    (g : Fin 2 → (ℝ × ℝ) → ℂ)
    (hm : jetWickAdaptedRadius D k < Real.pi) (hg : SourceRGShellBounds D k κ c₁ cΓ g)
    (hcost : cΓ ≤ cGram) (hc : 0 < cGram)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (U : SourceWord → Raw) (V : JetKernel p) (hV : U [] = V.value)
    (e : SourceWord) (he : 0 < e.length) (owner : Fin e.length → Fin (r + 1))
    (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (α : Fin (q + q + n) → JetLeg) (x : Fin (q + q + n) → Pt ⧸ Γ)
    (hblack : ∀ i : Fin q, (α (Fin.castAdd n (Fin.castAdd q i))).1.val % 2 = 0)
    (hwhite : ∀ i : Fin q, (α (Fin.castAdd n (Fin.natAdd q i))).1.val % 2 = 1)
    (b : Fin (r + 1) → Pt) (hb : ∀ i, (b i : Pt ⧸ Γ) = x ((a.words i).get (pivot i))) :
    let pins := Finset.univ.image owner
    let root := owner ⟨0, he⟩
    let τ := finiteVolumeBBFFlavorTwist p θ
    let child i := markedLiftedChild a mask τ U e owner i (fun j => α ((a.words i).get j))
    let base (i : Fin (r + 1)) := {y : Fin (a.words i).length → Pt //
      (∀ j, (y j : Pt ⧸ Γ) = x ((a.words i).get j)) ∧ (i ∉ pins → y (pivot i) = b i)}
    let value (i : Fin (r + 1)) := ∑' y : base i, child i y.val
    (∀ i, Summable (fun y : base i => ‖child i y.val‖)) →
    let s := infraredScale D.shell k
    let left (i : Fin q) := (α (Fin.castAdd n (Fin.castAdd q i)), x (Fin.castAdd n (Fin.castAdd q i)))
    let right (i : Fin q) := (α (Fin.castAdd n (Fin.natAdd q i)), x (Fin.castAdd n (Fin.natAdd q i)))
    let coeff := (((r + 1).factorial : ℂ)⁻¹ * (e.length.factorial : ℂ)⁻¹) *
      ∏ i, ((subword e owner i).length.factorial : ℂ)
    let Cgrid : Matrix (Fin q) (Fin q) ℂ := fun i j =>
      finiteVolumeBBFGridPairing Γ τ g (finiteVolumeBBFSiteLeg Γ (left i)) (finiteVolumeBBFSiteLeg Γ (right j))
    let G := fun l v : JetLeg × Pt => τ (infraredLabelFlavor l.1.1) (l.2 - v.2) *
      jetKernelOneStepUnitPairing s cGram (sourceRGShellPairing D g).value l v
    let J := jetKernelOneStepCovariance (finiteVolumeJetBBFUnitPairing Γ τ g s (cGram * s))
      (fun i => (α (Fin.castAdd n i), x (Fin.castAdd n i)))
    let I (M : Matrix (Fin q) (Fin q) ℂ) :=
      ∫ t in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
        (wickResidualMatrix h.1.val a.blackVertex a.whiteVertex M t h.2.val).det
    let C (z : Fin (q + q + n) → Pt) :=
      jetKernelOneStepCovariance G (fun j => (α (Fin.castAdd n j), z (Fin.castAdd n j)))
    let X := {z : Fin (q + q + n) → Pt // ∀ j, (z j : Pt ⧸ Γ) = x j}
    let Y := {η : Fin (r + 1) → Γ // η root = 0 ∧ ∀ i ∉ pins, η i = 0}
    let zeroImage : Y := ⟨0,rfl,fun _ _ => rfl⟩
    let factor := coeff * ((cGram * s : ℝ) : ℂ) ^ q *
      (s : ℂ) ^ ((∑ i, (left i).1.2.order) + ∑ j, (right j).1.2.order)
    let ends (v : X × Y) := ∏ i, child i
      (fun j => v.1.val ((a.words i).get j) - (v.2.val i).val)
    let lines (z : X) := contractionCovarianceProduct (C z.val) h.2.val
    let planar (z : X) := (factor * sourceRGWickHistorySign a h * ends (z, zeroImage)) *
      (lines z * I (C z.val))
    let defect (v : X × Y) := (factor * sourceRGWickHistorySign a h * ends v) *
      (lines v.1 * (if v.2 = zeroImage then I J - I (C v.1.val) else I J))
    Summable (fun z => ‖planar z‖) ∧ Summable (fun v => ‖defect v‖) ∧
      HasSum defect ((coeff * ∏ i, value i) * renormalizedVertexBBFChannel a Cgrid h.1.val h.2.val -
        ∑' z, planar z) := by
  intro pins root τ child base value hSum s left right coeff Cgrid G J I C X Y zeroImage
    factor ends lines planar defect
  have hτ (w : Fin 2) (x : Pt) : ‖τ w x‖ = 1 := by
    change ‖finiteVolumeJetChargeCharacter (jetBlackLabel w) (p w) x * θ x‖ = 1
    rw [norm_mul, hθ, mul_one]
    exact Complex.norm_exp_I_mul_ofReal _
  have hroot : root ∈ pins := Finset.mem_image.mpr ⟨⟨0, he⟩, Finset.mem_univ _, rfl⟩
  let ordinary (i : Fin (r + 1)) (y : Fin (a.words i).length → Pt) :=
    if i ∈ pins then 0 else child i y
  have hordinary i (y : Fin (a.words i).length → Pt) (t : Pt) :
      ordinary i (fun j => y j + t) = ordinary i y := by
    unfold ordinary
    split_ifs with hi
    · rfl
    · exact markedLiftedChild_translate_of_unassigned a mask θ V U hV e owner i hi _ y t
  have hchild (i : Fin (r + 1)) (y : Fin (a.words i).length → Pt) :
      (if i ∈ pins then child i else ordinary i) y = child i y := by
    by_cases hi : i ∈ pins <;> simp [hi, ordinary]
  have hbases := hmsosSampledShell_inputLiftProduct_hasSum Γ a (L := Unit)
    (fun i _ => if i ∈ pins then child i else ordinary i) (fun _ => ()) x 1
    (fun i y => i ∉ pins → y (pivot i) = b i) value
    (fun i => (hSum i).congr fun y => congrArg norm (hchild i y.val).symm)
    (fun i => (hSum i).of_norm.hasSum.congr_fun fun y => hchild i y.val)
  simp only [jetKernelOneStepInputProduct, one_mul] at hbases
  have hh := hmsosSampledShell_gridChannel_defect_hasSum_on_commonLifts Γ τ hτ D k κ c₁ cΓ cGram
    g hm hg hcost hc a h pins root hroot pivot α x hblack hwhite b hb ordinary child hordinary
    coeff value hbases.1 hbases.2
  let ends' (v : X × Y) :=
    ∏ i, if i ∈ pins then child i (fun j => v.1.val ((a.words i).get j) - (v.2.val i).val)
      else ordinary i (fun j => v.1.val ((a.words i).get j))
  have hend (v : X × Y) : ends' v = ends v := by
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : i ∈ pins
    · simp [hi]
    · simp only [ite_eq_right hi, ordinary, v.2.property.2 i hi, ZeroMemClass.coe_zero, sub_zero]
  let planar' (z : X) := (factor * sourceRGWickHistorySign a h * ends' (z, zeroImage)) *
    (lines z * I (C z.val))
  let defect' (v : X × Y) := (factor * sourceRGWickHistorySign a h * ends' v) *
    (lines v.1 * (if v.2 = zeroImage then I J - I (C v.1.val) else I J))
  have hp : planar' = planar := funext fun z =>
    congrArg (fun w : ℂ => (factor * sourceRGWickHistorySign a h * w) *
      (lines z * I (C z.val))) (hend (z,zeroImage))
  have hd : defect' = defect := funext fun v =>
    congrArg (fun w : ℂ => (factor * sourceRGWickHistorySign a h * w) *
      (lines v.1 * (if v.2 = zeroImage then I J - I (C v.1.val) else I J))) (hend v)
  change Summable (fun z => ‖planar' z‖) ∧ Summable (fun v => ‖defect' v‖) ∧
    HasSum defect' ((coeff * ∏ i, value i) * renormalizedVertexBBFChannel a Cgrid h.1.val h.2.val -
      ∑' z, planar' z) at hh
  rw [hp, hd] at hh
  exact hh

end TiltedIsing.Impl.RG.Packet3


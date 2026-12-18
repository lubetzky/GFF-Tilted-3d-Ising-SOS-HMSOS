-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointAbsoluteLift
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLiftedTree
import Mathlib.Tactic

/-! # Signed quotient comparison with an absolute marked row -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann MeasureTheory
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

private theorem absoluteLift_translate (Γ : AddSubgroup (ℤ × ℤ))
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (root : Fin (r + 1))
    (z : Fin (q + q + n) → JetLeg × Q[Γ])
    (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (base : Fin (r + 1) → ℤ × ℤ)
    (hbase : ∀ i, (base i : Q[Γ]) = (z ((a.words i).get (pivot i))).2) :
    let x (i : Fin (r + 1)) (j : Fin (a.words i).length) := (z ((a.words i).get j)).2
    let Y (i : Fin (r + 1)) := {y : Fin (a.words i).length → ℤ × ℤ //
      (i ≠ root → y (pivot i) = 0) ∧
        ∀ j, (y j : Q[Γ]) = x i j - if i = root then 0 else x i (pivot i)}
    let E := witnessEndpoint_absoluteLiftEquiv Γ a root pivot z base hbase
    let e₀ : {η : Fin (r + 1) → Γ // η root = 0} := ⟨0, rfl⟩
    let Z (y : (i : Fin (r + 1)) → Y i) := (E.symm (y,e₀)).val
    ∀ (y : (i : Fin (r + 1)) → Y i) (η : {η : Fin (r + 1) → Γ // η root = 0}) (j),
      (E.symm (y, η)).val j = ((Z y j).1, (Z y j).2 + (η.val (a.owner j)).val) := by
  intro x Y E e₀ Z y η j
  have h₁ := witnessEndpoint_absoluteLiftEquiv_symm_apply Γ a root pivot z base hbase y η j
  have h₀ := witnessEndpoint_absoluteLiftEquiv_symm_apply Γ a root pivot z base hbase y e₀ j
  change (E.symm (y,η)).val j = _ at h₁
  change Z y j = _ at h₀
  rw [h₁, h₀]
  by_cases hj : a.owner j = root
  · simp only [hj, ite_true, add_zero, η.property, AddSubgroup.coe_zero]
  · simp only [ite_eq_right hj, e₀, Pi.zero_apply, AddSubgroup.coe_zero, add_zero, add_assoc]

private theorem absoluteLift_input_eq (Γ : AddSubgroup (ℤ × ℤ))
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (root : Fin (r + 1))
    (z : Fin (q + q + n) → JetLeg × Q[Γ])
    (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (base : Fin (r + 1) → ℤ × ℤ)
    (hbase : ∀ i, (base i : Q[Γ]) = (z ((a.words i).get (pivot i))).2)
    (V : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → ℤ × ℤ) → ℂ)
    (hV : ∀ i, i ≠ root → ∀ α x t, V i α (fun j => x j + t) = V i α x) :
    let x (i : Fin (r + 1)) (j : Fin (a.words i).length) := (z ((a.words i).get j)).2
    let Y (i : Fin (r + 1)) := {y : Fin (a.words i).length → ℤ × ℤ //
      (i ≠ root → y (pivot i) = 0) ∧
        ∀ j, (y j : Q[Γ]) = x i j - if i = root then 0 else x i (pivot i)}
    let E := witnessEndpoint_absoluteLiftEquiv Γ a root pivot z base hbase
    let F (i : Fin (r + 1)) (y : Y i) := V i (fun j => (z ((a.words i).get j)).1) y.val
    ∀ (y : (i : Fin (r + 1)) → Y i) (η : {η : Fin (r + 1) → Γ // η root = 0}),
      jetKernelOneStepInputProduct a V (E.symm (y,η)).val = ∏ i, F i (y i) := by
  intro x Y E F y η
  unfold jetKernelOneStepInputProduct
  apply Finset.prod_congr rfl
  intro i _
  have hslot (j : Fin (a.words i).length) :
      (E.symm (y,η)).val ((a.words i).get j) =
        ((z ((a.words i).get j)).1, (y i).val j +
          if i = root then 0 else base i + (η.val i).val) := by
    have hh := witnessEndpoint_absoluteLiftEquiv_symm_apply Γ a root pivot z base hbase y η
      ((a.words i).get j)
    have he : (⟨a.owner ((a.words i).get j), a.wordSlot ((a.words i).get j)⟩ :
        Σ v : Fin (r + 1), Fin (a.words v).length) = ⟨i, j⟩ :=
      a.word_slots_bijective.1 (a.get_wordSlot ((a.words i).get j))
    refine hh.trans ?_
    exact congrArg (fun p : Σ v : Fin (r + 1), Fin (a.words v).length =>
      ((z ((a.words i).get j)).1, (y p.1).val p.2 +
        if p.1 = root then 0 else base p.1 + (η.val p.1).val)) he
  simp_rw [hslot]
  by_cases hi : i = root
  · simp only [F, ite_eq_left hi, add_zero]
  · exact hV i hi _ _ _

private theorem signed_comparison_reindex {X Y Z : Type*} (E : X ≃ Y × Z)
    (a : ℂ) (P D : X → ℂ) (P₀ D₀ : Y → Z → ℂ)
    (hP : ∀ y z, P (E.symm (y,z)) = P₀ y z)
    (hD : ∀ y z, D (E.symm (y,z)) = D₀ y z)
    (hp : Summable (fun p : Y × Z => ‖P₀ p.1 p.2‖))
    (hd : Summable (fun p : Y × Z => ‖D₀ p.1 p.2‖))
    (heq : a - (∑' y, ∑' z, P₀ y z) = ∑' y, ∑' z, D₀ y z) :
    Summable (fun w => ‖P w‖) ∧ Summable (fun w => ‖D w‖) ∧
      a - (∑' w, P w) = ∑' w, D w := by
  have hpf : (fun p => P (E.symm p)) = (fun p => P₀ p.1 p.2) := funext (fun ⟨y,z⟩ => hP y z)
  have hdf : (fun p => D (E.symm p)) = (fun p => D₀ p.1 p.2) := funext (fun ⟨y,z⟩ => hD y z)
  have hpabs : Summable (fun p => ‖P (E.symm p)‖) :=
    (congrArg (fun f : Y × Z → ℂ => Summable (fun p => ‖f p‖)) hpf).mpr hp
  have hdabs : Summable (fun p => ‖D (E.symm p)‖) :=
    (congrArg (fun f : Y × Z → ℂ => Summable (fun p => ‖f p‖)) hdf).mpr hd
  refine ⟨E.symm.summable_iff.mp hpabs, E.symm.summable_iff.mp hdabs, ?_⟩
  rw [← E.symm.tsum_eq P, ← E.symm.tsum_eq D]
  change a - (∑' p, P (E.symm p)) = ∑' p, D (E.symm p)
  rwa [hpf, hdf, hp.of_norm.tsum_prod, hd.of_norm.tsum_prod]

/-- At a fixed quotient word the signed torus-minus-planar comparison
remains exact when the marked input is periodized in its absolute
positions (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). Summability and the signed identity both
use the full residual integral. -/
theorem witnessEndpoint_quotientTree_sub_eq_absoluteLiftSum
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w x, ‖τ w x‖ = 1)
    (D : AdaptedInfraredCutoffData) (k : ℕ) (κ c₁ cΓ cGram : ℝ)
    (g : Fin 2 → (ℝ × ℝ) → ℂ)
    (hm : jetWickAdaptedRadius D k < Real.pi) (hg : SourceRGShellBounds D k κ c₁ cΓ g)
    (hcost : cΓ ≤ cGram)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex) (root : Fin (r + 1))
    (z : Fin (q + q + n) → JetLeg × Q[Γ])
    (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (base : Fin (r + 1) → ℤ × ℤ)
    (hbase : ∀ i, (base i : Q[Γ]) = (z ((a.words i).get (pivot i))).2)
    (V : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → ℤ × ℤ) → ℂ)
    (hV : ∀ i, i ≠ root → ∀ α x t, V i α (fun j => x j + t) = V i α x)
    (U : Fin (r + 1) → ℂ) (coeff : ℂ) :
    let x (i : Fin (r + 1)) (j : Fin (a.words i).length) := (z ((a.words i).get j)).2
    let Y (i : Fin (r + 1)) := {y : Fin (a.words i).length → ℤ × ℤ //
      (i ≠ root → y (pivot i) = 0) ∧
        ∀ j, (y j : Q[Γ]) = x i j - if i = root then 0 else x i (pivot i)}
    let F (i : Fin (r + 1)) (y : Y i) := V i (fun j => (z ((a.words i).get j)).1) y.val
    (∀ i, Summable (fun y => ‖F i y‖)) → (∀ i, HasSum (F i) (U i)) →
    let s := infraredScale D.shell k
    let J := jetKernelOneStepCovariance (finiteVolumeJetBBFUnitPairing Γ τ g s (cGram * s))
      (fun j => z (Fin.castAdd n j))
    let G := fun l m : JetLeg × (ℤ × ℤ) =>
      let v := l.2 - m.2
      τ (infraredLabelFlavor l.1.1) v *
        jetKernelOneStepUnitPairing s cGram (sourceRGShellPairing D g).value (l.1, v) (m.1, 0)
    let X := {w : Fin (q + q + n) → JetLeg × (ℤ × ℤ) // ∀ j,
      ((w j).1, ((w j).2 : Q[Γ])) = z j}
    let C (w : X) := jetKernelOneStepCovariance G (fun j => w.val (Fin.castAdd n j))
    let I (M : Matrix (Fin q) (Fin q) ℂ) :=
      ∫ t in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
        (wickResidualMatrix h.1.val a.blackVertex a.whiteVertex M t h.2.val).det
    let planar (w : X) := coeff * jetKernelOneStepInputProduct a V w.val *
      (contractionCovarianceProduct (C w) h.2.val * I (C w))
    let defect (w : X) := coeff * jetKernelOneStepInputProduct a V w.val *
      (contractionCovarianceProduct (C w) h.2.val * (I J - I (C w)))
    Summable (fun w => ‖planar w‖) ∧ Summable (fun w => ‖defect w‖) ∧
      coeff * ((∏ i, U i) * (contractionCovarianceProduct J h.2.val * I J)) -
        (∑' w, planar w) = ∑' w, defect w := by
  intro x Y F hF hU s J G X C I planar defect
  let E : X ≃ ((i : Fin (r + 1)) → Y i) × {η : Fin (r + 1) → Γ // η root = 0} :=
    witnessEndpoint_absoluteLiftEquiv Γ a root pivot z base hbase
  let e₀ : {η : Fin (r + 1) → Γ // η root = 0} := ⟨0, rfl⟩
  let Z (y : (i : Fin (r + 1)) → Y i) := (E.symm (y,e₀)).val
  have hZ (y) (j) : ((Z y j).1, ((Z y j).2 : Q[Γ])) = z j :=
    (E.symm (y,e₀)).property j
  have htranslate := absoluteLift_translate Γ a root z pivot base hbase
  have hinput := absoluteLift_input_eq Γ a root z pivot base hbase V hV
  have hcov (y) (η : {η : Fin (r + 1) → Γ // η root = 0}) :
      C (E.symm (y,η)) = jetKernelOneStepCovariance G
        (fun j => ((Z y (Fin.castAdd n j)).1, (Z y (Fin.castAdd n j)).2 +
          (η.val (a.owner (Fin.castAdd n j))).val)) := by
    dsimp only [C]
    congr 1
    funext j
    exact htranslate y η (Fin.castAdd n j)
  have hsigned := sourceRGShellBounds_selectedTree_sub_eq_endpointLiftSum Γ τ hτ D k κ c₁ cΓ cGram
    g hm hg hcost a h root z Z hZ F U hF hU coeff
  let CL (y : (i : Fin (r + 1)) → Y i) (η : {η : Fin (r + 1) → Γ // η root = 0}) :=
    jetKernelOneStepCovariance G
      (fun j => ((Z y (Fin.castAdd n j)).1, (Z y (Fin.castAdd n j)).2 +
        (η.val (a.owner (Fin.castAdd n j))).val))
  let P₀ (y : (i : Fin (r + 1)) → Y i) (η : {η : Fin (r + 1) → Γ // η root = 0}) :=
    coeff * (∏ i, F i (y i)) *
      (contractionCovarianceProduct (CL y η) h.2.val * I (CL y η))
  let D₀ (y : (i : Fin (r + 1)) → Y i) (η : {η : Fin (r + 1) → Γ // η root = 0}) :=
    coeff * (∏ i, F i (y i)) *
      (contractionCovarianceProduct (CL y η) h.2.val * (I J - I (CL y η)))
  rcases hsigned with ⟨hP₀, hD₀, heq⟩
  let Yall := ((i : Fin (r + 1)) → Y i) × {η : Fin (r + 1) → Γ // η root = 0}
  have hP₀' : Summable (fun p : Yall => ‖P₀ p.1 p.2‖) := hP₀
  have hD₀' : Summable (fun p : Yall => ‖D₀ p.1 p.2‖) := hD₀
  have hp (y) (η) : planar (E.symm (y,η)) = P₀ y η := by
    dsimp only [planar, P₀]
    rw [hinput, show C (E.symm (y,η)) = CL y η from hcov y η]
  have hd (y) (η) : defect (E.symm (y,η)) = D₀ y η := by
    dsimp only [defect, D₀]
    rw [hinput, show C (E.symm (y,η)) = CL y η from hcov y η]
  exact signed_comparison_reindex E _ planar defect P₀ D₀ hp hd hP₀' hD₀' heq

end TiltedIsing.Impl.Transfer

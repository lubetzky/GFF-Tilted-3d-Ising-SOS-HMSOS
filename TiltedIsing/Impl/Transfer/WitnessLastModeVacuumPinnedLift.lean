-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLiftedEndpoints
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLiftedTree
import Mathlib.Tactic

/-! # Signed shell comparison at a fully integrated occurrence (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]) -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann MeasureTheory
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- At one signed vacuum channel, expand the quotient tree lines and the
incoming kernels at a common pinned occurrence. The two residual integrals
are compared on the same lifts, including at retained degree zero. -/
theorem witnessLastMode_pinnedTree_sub_eq_liftSum
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w x, ‖τ w x‖ = 1)
    (D : AdaptedInfraredCutoffData) (k : ℕ) (κ c₁ cΓ cGram : ℝ)
    (g : Fin 2 → (ℝ × ℝ) → ℂ)
    (hm : jetWickAdaptedRadius D k < Real.pi) (hg : SourceRGShellBounds D k κ c₁ cΓ g)
    (hcost : cΓ ≤ cGram)
    {r q : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + 0))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex) (root : Fin (r + 1))
    (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (z : {z : Fin (q + q + 0) → JetLeg × Q[Γ] //
      (z ((a.words root).get (pivot root))).2 = 0})
    (base : {base : Fin (r + 1) → ℤ × ℤ // base root = 0})
    (hbase : ∀ i, (base.val i : Q[Γ]) = (z.val ((a.words i).get (pivot i))).2)
    (V : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → ℤ × ℤ) → ℂ)
    (hV : ∀ i α x t, V i α (fun j => x j + t) = V i α x)
    (U : Fin (r + 1) → ℂ) (coeff : ℂ) :
    let x (i : Fin (r + 1)) (j : Fin (a.words i).length) := (z.val ((a.words i).get j)).2
    let Y (i : Fin (r + 1)) := {y : Fin (a.words i).length → ℤ × ℤ //
      y (pivot i) = 0 ∧ ∀ j, (y j : Q[Γ]) = x i j - x i (pivot i)}
    let F (i : Fin (r + 1)) (y : Y i) := V i (fun j => (z.val ((a.words i).get j)).1) y.val
    (∀ i, Summable (fun y => ‖F i y‖)) → (∀ i, HasSum (F i) (U i)) →
    let s := infraredScale D.shell k
    let J := jetKernelOneStepCovariance (finiteVolumeJetBBFUnitPairing Γ τ g s (cGram * s))
      (fun j => z.val (Fin.castAdd 0 j))
    let G := fun l m : JetLeg × (ℤ × ℤ) =>
      let v := l.2 - m.2
      τ (infraredLabelFlavor l.1.1) v *
        jetKernelOneStepUnitPairing s cGram (sourceRGShellPairing D g).value (l.1, v) (m.1, 0)
    let X := {w : {w : Fin (q + q + 0) → JetLeg × (ℤ × ℤ) //
      (w ((a.words root).get (pivot root))).2 = 0} //
        (fun l => (l.1, (l.2 : Q[Γ]))) ∘ w.val = z.val}
    let C (w : X) := jetKernelOneStepCovariance G (fun j => w.val.val (Fin.castAdd 0 j))
    let I (M : Matrix (Fin q) (Fin q) ℂ) :=
      ∫ t in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
        (wickResidualMatrix h.1.val a.blackVertex a.whiteVertex M t h.2.val).det
    let planar (w : X) := coeff * jetKernelOneStepInputProduct a V w.val.val *
      (contractionCovarianceProduct (C w) h.2.val * I (C w))
    let defect (w : X) := coeff * jetKernelOneStepInputProduct a V w.val.val *
      (contractionCovarianceProduct (C w) h.2.val * (I J - I (C w)))
    Summable (fun w => ‖planar w‖) ∧ Summable (fun w => ‖defect w‖) ∧
      coeff * ((∏ i, U i) * (contractionCovarianceProduct J h.2.val * I J)) -
        (∑' w, planar w) = ∑' w, defect w := by
  intro x Y F hF hU s J G X C I planar defect
  let E : X ≃ ((i : Fin (r + 1)) → Y i) × {η : Fin (r + 1) → Γ // η root = 0} :=
    finiteVolumeBBFPinnedEndpointLiftEquiv Γ a root pivot z base hbase
  let e₀ : {η : Fin (r + 1) → Γ // η root = 0} := ⟨0, rfl⟩
  let Z (y : (i : Fin (r + 1)) → Y i) := (E.symm (y, e₀)).val.val
  have hZ (y) (j) : ((Z y j).1, ((Z y j).2 : Q[Γ])) = z.val j :=
    congrFun (E.symm (y, e₀)).property j
  have hshift (y : (i : Fin (r + 1)) → Y i) (η : {η : Fin (r + 1) → Γ // η root = 0}) j :
      (E.symm (y, η)).val.val j = ((Z y j).1, (Z y j).2 + (η.val (a.owner j)).val) := by
    have h₁ := finiteVolumeBBFPinnedEndpointLiftEquiv_symm_apply Γ a root pivot z base hbase y η j
    have h₀ := finiteVolumeBBFPinnedEndpointLiftEquiv_symm_apply Γ a root pivot z base hbase y e₀ j
    change (E.symm (y, η)).val.val j = _ at h₁
    change Z y j = _ at h₀
    rw [h₁, h₀]
    simp [e₀, add_assoc]
  have hinput (y : (i : Fin (r + 1)) → Y i) (η : {η : Fin (r + 1) → Γ // η root = 0}) :
      jetKernelOneStepInputProduct a V (E.symm (y, η)).val.val = ∏ i, F i (y i) := by
    unfold jetKernelOneStepInputProduct
    apply Finset.prod_congr rfl
    intro i _
    have hslot (j : Fin (a.words i).length) :
        (E.symm (y, η)).val.val ((a.words i).get j) =
          ((z.val ((a.words i).get j)).1, (y i).val j + (base.val i + (η.val i).val)) := by
      have he : (⟨a.owner ((a.words i).get j), a.wordSlot ((a.words i).get j)⟩ :
          Σ v : Fin (r + 1), Fin (a.words v).length) = ⟨i, j⟩ :=
        a.word_slots_bijective.1 (a.get_wordSlot ((a.words i).get j))
      refine (finiteVolumeBBFPinnedEndpointLiftEquiv_symm_apply Γ a root pivot z base hbase
        y η ((a.words i).get j)).trans ?_
      exact congrArg (fun p : Σ v : Fin (r + 1), Fin (a.words v).length =>
        ((z.val ((a.words i).get j)).1, (y p.1).val p.2 + (base.val p.1 + (η.val p.1).val))) he
    simp_rw [hslot]
    exact hV i _ _ _
  let C₀ (y : (i : Fin (r + 1)) → Y i) (η : {η : Fin (r + 1) → Γ // η root = 0}) :=
    jetKernelOneStepCovariance G
      (fun j => ((Z y (Fin.castAdd 0 j)).1, (Z y (Fin.castAdd 0 j)).2 +
        (η.val (a.owner (Fin.castAdd 0 j))).val))
  have hcov (y : (i : Fin (r + 1)) → Y i) (η : {η : Fin (r + 1) → Γ // η root = 0}) :
      C (E.symm (y, η)) = C₀ y η := by
    dsimp only [C, C₀]
    congr 1
    funext j
    exact hshift y η (Fin.castAdd 0 j)
  let P₀ y η := coeff * (∏ i, F i (y i)) * (contractionCovarianceProduct (C₀ y η) h.2.val * I (C₀ y η))
  let D₀ y η := coeff * (∏ i, F i (y i)) *
    (contractionCovarianceProduct (C₀ y η) h.2.val * (I J - I (C₀ y η)))
  obtain ⟨hp, hd, heq⟩ := sourceRGShellBounds_selectedTree_sub_eq_endpointLiftSum Γ τ hτ D k
    κ c₁ cΓ cGram g hm hg hcost a h root z.val Z hZ F U hF hU coeff
  let Yall := ((i : Fin (r + 1)) → Y i) × {η : Fin (r + 1) → Γ // η root = 0}
  have hp₀ : Summable (fun v : Yall => ‖P₀ v.1 v.2‖) := hp
  have hd₀ : Summable (fun v : Yall => ‖D₀ v.1 v.2‖) := hd
  have hp' (v : ((i : Fin (r + 1)) → Y i) × {η : Fin (r + 1) → Γ // η root = 0}) :
      planar (E.symm v) = P₀ v.1 v.2 := by
    rcases v with ⟨y, η⟩
    dsimp only [planar, P₀]
    rw [hinput, hcov]
  have hd' (v : ((i : Fin (r + 1)) → Y i) × {η : Fin (r + 1) → Γ // η root = 0}) :
      defect (E.symm v) = D₀ v.1 v.2 := by
    rcases v with ⟨y, η⟩
    dsimp only [defect, D₀]
    rw [hinput, hcov]
  refine ⟨E.symm.summable_iff.mp (hp₀.congr (fun _ => congrArg norm (hp' _).symm)),
    E.symm.summable_iff.mp (hd₀.congr (fun _ => congrArg norm (hd' _).symm)), ?_⟩
  rw [← E.symm.tsum_eq planar, ← E.symm.tsum_eq defect]
  simp_rw [hp', hd']
  rw [hp₀.of_norm.tsum_prod, hd₀.of_norm.tsum_prod]
  exact heq

end TiltedIsing.Impl.Transfer

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceAllocatedIncomingFourier
public import TiltedIsing.Impl.RG.CoefficientRgReferenceFlavorSupport
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Absolute mass of the rooted incoming children -/

public section

open scoped BigOperators
open TiltedIsing.Impl.Reference

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3

private theorem incomingChild_phase_norm {f : ℕ} (α : Fin f → Fin 4)
    (p : Fin f → ℝ × ℝ) (x : Fin f → Pt) : ‖jetSymbolPhase α p x‖ = 1 := by
  unfold jetSymbolPhase
  rw [Complex.norm_exp, Complex.mul_re]
  simp

private theorem incomingChild_summable_of_finite_weight {I J : Type*} [Finite J]
    (key : I → J) (a : I → ℝ) (c : J → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hc : ∀ j, 0 < c j)
    (h : Summable (fun i => a i * c (key i))) : Summable a := by
  let S := Σ j, {i : I // key i = j}
  let E : S ≃ I := Equiv.sigmaFiberEquiv key
  have hs : Summable (fun u : S => a u.2.val * c u.1) := by
    have he := E.summable_iff.mpr h
    change Summable (fun u : S => a u.2.val * c (key u.2.val)) at he
    exact he.congr fun u => congrArg (fun j => a u.2.val * c j) u.2.property
  have hσ := (summable_sigma_of_nonneg (f := fun u : S => a u.2.val * c u.1)
    (fun u => mul_nonneg (ha _) (hc u.1).le)).mp hs
  apply E.summable_iff.mp
  exact (summable_sigma_of_nonneg (fun u : S => ha u.2.val)).mpr
    ⟨fun j => (summable_mul_right_iff (hc j).ne').mp (hσ.1 j), Summable.of_finite⟩

/-- A small diagonal physical momentum stays in the incoming band and
lets every fixed derivative factor be divided out. -/
theorem incomingChildMass_of_hasSum
    (D : AdaptedInfraredCutoffData) (j : ℕ) {r N m : ℕ}
    (A : GaussianOccurrenceFamily (Fin r) N) (owner : Fin (m+1) → Fin r)
    (pivot : (i : Fin r) → Fin (A.words i).length)
    (v : Fin r) (hf : 2 ≤ (A.words v).length) (hPivot : pivot v = ⟨0, by omega⟩)
    (U : SourceWord → Raw)
    (hNeutral : ∀ e f (a : Fin f → JetLeg) x,
      (∑ k, referenceFlavorCharge (a k).1) ≠ 0 → U e f a x = 0) :
    let f := (A.words v).length
    let l := (item5AllocationSlots owner v).length
    let s := nativeUVC3LatticeSlots f l hf
    (∀ (α : Fin f → Fin 4) (col : Fin l → Fin 3) (p : ℝ × ℝ),
      momentumNorm (D.A p) < 2 * infraredScale D.shell j →
      (∑ k, referenceFlavorCharge (α k)) = 0 →
      ∃ value, HasSum (fun y : (Fin f → JetMultiIndex) × RGAnchoredPositionTuple (f+l-1) =>
        let x := y.2.val ∘ s.symm
        let e := fun t => (selectedPatchFourierCoord (x (.inr t)), col t)
        U (List.ofFn e) f (fun t => (α t,y.1 t)) (x ∘ Sum.inl) *
          (jetSymbolPhase α (fun _ => p) (x ∘ Sum.inl) * jetWordMultiplier α y.1 (fun _ => p)) *
          ∏ t : Fin l, o4WardSamplingPhase 0 (rgIntegerDisplacement (x (.inr t)))) value) →
    Summable (fun y : Item5ChildAllocation (L := JetLeg) A pivot owner v =>
      ‖U ((item5AllocationSlots owner v).map y.2) f (fun k => (y.1.val k).1)
        (fun k => (y.1.val k).2)‖) := by
  classical
  intro f l s hIncoming
  let slots := item5AllocationSlotsEquiv owner v
  let radius := 2 * infraredScale D.shell j
  let C := momentumNorm (D.A (1, 1))
  have hC : 0 ≤ C := momentumNorm_nonneg _
  have hR : 0 < radius := by unfold radius infraredScale; positivity [D.shell.dStar.property]
  let ε := radius / (C + 1)
  have hε : 0 < ε := div_pos hR (by linarith)
  let p : ℝ × ℝ := (ε, ε)
  have hp : momentumNorm (D.A p) < radius := by
    have hpEq : p = ε • ((1, 1) : ℝ × ℝ) := by simp [p, Prod.smul_def]
    rw [hpEq, map_smul]
    change momentumNorm (ε * (D.A (1,1)).1, ε * (D.A (1,1)).2) < radius
    rw [momentumNorm_scale _ _ hε]
    change ε * C < radius
    calc
      _ < ε * (C + 1) := mul_lt_mul_of_pos_left (by linarith) hε
      _ = _ := div_mul_cancel₀ _ (show C + 1 ≠ 0 by positivity)
  let Y := Item5ChildAllocation (L := JetLeg) A pivot owner v
  let K (y : Y) := U ((item5AllocationSlots owner v).map y.2) f
    (fun k => (y.1.val k).1) (fun k => (y.1.val k).2)
  let key (y : Y) : (Fin f → Fin 4) × (Fin l → Fin 3) :=
    (fun k => (y.1.val k).1.1, fun k => (y.2 (slots k)).2)
  apply (Equiv.sigmaFiberEquiv key).summable_iff.mp
  apply (summable_sigma_of_nonneg (fun _ => norm_nonneg _)).mpr
  refine ⟨?_, Summable.of_finite⟩
  rintro ⟨α,col⟩
  let X := {y : Y // key y = (α,col)}
  change Summable (fun y : X => ‖K y.val‖)
  have ha (y : X) (k : Fin f) : (y.val.1.val k).1.1 = α k :=
    congrFun (congrArg Prod.fst y.property) k
  have hb (y : X) (k : Fin l) : (y.val.2 (slots k)).2 = col k :=
    congrFun (congrArg Prod.snd y.property) k
  by_cases h : (∑ k, referenceFlavorCharge (α k)) = 0
  · obtain ⟨value, hTest⟩ := hIncoming α col p hp h
    have hSum := packet9RouteB_allocatedIncoming_hasSum A pivot owner v hf hPivot U α col
      (fun _ => p) (fun _ => 0) value hTest
    let E : X ≃ {y : Y // (∀ k, (y.1.val k).1.1 = α k) ∧
        ∀ k, (y.2 (slots k)).2 = col k} :=
      Equiv.subtypeEquivRight fun y =>
        ⟨fun hy => ⟨ha ⟨y,hy⟩, hb ⟨y,hy⟩⟩,
          fun hy => Prod.ext (funext hy.1) (funext hy.2)⟩
    let a (y : X) (k : Fin f) := (y.val.1.val k).1.2
    let c (δ : Fin f → JetMultiIndex) := ‖jetWordMultiplier α δ (fun _ => p)‖
    have hc (δ) : c δ ≠ 0 := by
      apply norm_ne_zero_iff.mpr
      unfold jetWordMultiplier jetLegMultiplier
      exact Finset.prod_ne_zero_iff.mpr fun k _ =>
        Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _
          (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (mul_ne_zero
            (by unfold jetLabelSign; split <;> norm_num)
            (by simpa [jetMomentumCoordinate, p, ite_self] using hε.ne'))))
    have hMass : Summable (fun y : X => ‖K y.val‖ * c (a y)) := by
      have hm := E.summable_iff.mpr hSum.summable.norm
      have hE (y : X) : (E y).val = y.val := rfl
      simpa only [Function.comp_def, hE, K, c, a, norm_mul, incomingChild_phase_norm,
        o4WardSamplingPhase_norm, norm_prod, Finset.prod_const_one, mul_one, one_mul] using hm
    exact incomingChild_summable_of_finite_weight a (fun y => ‖K y.val‖) c
      (fun _ => norm_nonneg _) (fun δ => lt_of_le_of_ne (norm_nonneg _) (hc δ).symm) hMass
  · have hz (y : X) : K y.val = 0 := by
      apply hNeutral
      simpa only [ha] using h
    simp only [hz, norm_zero, summable_zero]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialCorrectionOrder
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialCorrectionFiber
public import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedAlignedChoice

/-! # Positive finite correction orders as canonical rows -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Transfer

private def vacuumPlanarSpatial_correctionDegreeEquiv (cut : ℕ) :
    {f : ℕ // Even (f+2) ∧ f+2 ≤ 2*cut} ≃
      ↥((Finset.range (2*cut+1)).filter (fun n => 2 ≤ n ∧ Even n)) where
  toFun f := ⟨f.val + 2, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le f.property.2), Nat.le_add_left 2 f.val, f.property.1⟩⟩
  invFun n := ⟨n.val - 2, by
    obtain ⟨hn, htwo, heven⟩ := Finset.mem_filter.mp n.property
    rw [Nat.sub_add_cancel htwo]
    exact ⟨heven, Nat.le_of_lt_succ (Finset.mem_range.mp hn)⟩⟩
  left_inv f := Subtype.ext (Nat.add_sub_cancel f.val 2)
  right_inv n := Subtype.ext (Nat.sub_add_cancel (Finset.mem_filter.mp n.property).2.1)

private def vacuumPlanarSpatial_correctionTupleEquiv
    {r : ℕ} (V : Finset Pt) (cut : ℕ) :
    (Fin (r+1) → VacuumPlanarSpatialJetWord V (2*cut)) ≃
      (Σ F : Fin (r+1) → Fin cut,
        (i : Fin (r+1)) → Fin ((hmsosSampledShell_completeDegreeEquiv cut (F i)).val + 2) →
          JetLeg × V) :=
  let D := (hmsosSampledShell_completeDegreeEquiv cut).trans
    (vacuumPlanarSpatial_correctionDegreeEquiv cut)
  let e : VacuumPlanarSpatialJetWord V (2*cut) ≃
      Σ j : Fin cut, Fin ((hmsosSampledShell_completeDegreeEquiv cut j).val + 2) → JetLeg × V :=
    (Equiv.sigmaCongr D (fun _ => Equiv.refl _)).symm
  (Equiv.piCongrRight fun _ => e).trans
    { toFun := fun x => ⟨fun i => (x i).1, fun i => (x i).2⟩
      invFun := fun x i => ⟨x.1 i, x.2 i⟩
      left_inv := fun x => funext fun i => Sigma.eta (x i)
      right_inv := fun x => by cases x; rfl }

/-- The positive exterior polynomial of one correction order is the
finite sum of the canonical signed rows at those input degrees.
The first order includes the pairless selections, and every higher
order uses the same positive canonical datum type. -/
theorem vacuumPlanarSpatial_correctionOrder_positive_eq_boundedRows
    {m : ℕ} {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (V : Finset Pt) (cut : ℕ) (ix : Fin m ≃ JetLeg × V) (U : Raw) (r : ℕ) :
    let C : Matrix (Fin m) (Fin m) ℂ := fun i j =>
      g.value ((ix i).1, (ix i).2.val) ((ix j).1, (ix j).2.val)
    let word (a : VacuumPlanarSpatialJetWord V (2*cut)) := List.ofFn a.2
    let c (a : VacuumPlanarSpatialJetWord V (2*cut)) :=
      ((a.1.val.factorial : ℂ)⁻¹ *
        U a.1.val (fun i => (a.2 i).1) (fun i => (a.2 i).2.val))
    let v := vacuumPlanarSpatial_jetGenerator ix
    let restricted := vacuumPlanarSpatialRestrict V (fun _ => U) []
    vacuumPlanarSpatial_positivePart m
      (finiteVolumeBBFOrderPolynomial C word c (fun a => decide (a.1.1.val % 2 = 0))
        ix.symm ix.symm v r) =
      ((r+1).factorial : ℂ)⁻¹ •
        ∑ F : Fin (r+1) → Fin cut,
          let f := fun i => (hmsosSampledShell_completeDegreeEquiv cut (F i)).val
          ∑ e : ↥(jetKernelOneStepRetainedBox f),
            ∑ S : JetKernelOneStepSelections (fun i => f i+2) e.val,
              ∑ k : JetKernelOneStepColorFiber f e.val S,
                let a := jetKernelOneStepDatumOfFiber (Nat.succ_pos r) f e.val S k
                (a.external.factorial : ℂ)⁻¹ •
                  (∑ α : Fin a.external → JetLeg, ∑ x : Fin a.external → V,
                    sourceRGRawColorContraction g (r+1) a (fun _ => restricted)
                      a.external α (Subtype.val ∘ x) •
                      ExteriorAlgebra.ιMulti ℂ a.external (fun j => v (α j,x j))) := by
  classical
  intro C word c v restricted
  let E := vacuumPlanarSpatial_correctionTupleEquiv (r := r) V cut
  unfold finiteVolumeBBFOrderPolynomial
  rw [← Finset.smul_sum, ← E.symm.sum_comp, Fintype.sum_sigma, map_smul, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro F _
  let f := fun i => (hmsosSampledShell_completeDegreeEquiv cut (F i)).val
  exact vacuumPlanarSpatial_completeDegree_positive_eq_canonical g V ix f
    (fun i => (hmsosSampledShell_completeDegreeEquiv cut (F i)).property.1) (fun _ => U) v

end TiltedIsing.Impl.RG.Packet3


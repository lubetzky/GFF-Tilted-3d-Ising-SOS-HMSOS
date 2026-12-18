-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowRetainedShapeFibre
public import TiltedIsing.Impl.Reference.PlaneFibre

/-! # Lattice data and sorted plane picks at fixed incoming words -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference.Packet7R1

/-- At fixed word degrees and local input permutations, the lattice data
with the required colours enumerate the plane retained subsets exactly once.
The colour condition is the one for the unalternated receiving words. -/
@[expose] noncomputable def routeBRetainedDatumFibreEquiv
    {r : ℕ} {d : Fin (r+1) → ℕ} (legs : ∀ i, Fin (d i+2) → SelectedPlaneLeg)
    (π : ∀ i, Equiv.Perm (Fin (d i+2))) (he : ∀ i, Even (d i+2)) :
    NativePositionRetainedSubset (fun i => d i+2) (fun i l => (legs i l).1) ≃
      {a : JetKernelOneStepColorDatum (r+1) // ∃ h : a.degree = d,
        ∀ i l, a.color i (Fin.cast (congrArg (· + 2) (congrFun h i).symm) l) =
          !(legs i (π i l)).1.2} := by
  let toDatum (K : NativePositionRetainedSubset (fun i => d i+2) (fun i l => (legs i l).1)) :=
    planeLatticeDatum K π he
  refine Equiv.ofBijective (fun K => ⟨toDatum K, rfl, fun _ _ => rfl⟩) ⟨?_, ?_⟩
  · intro K L h
    exact planeLatticeDatum_injective π he (congrArg Subtype.val h)
  · rintro ⟨⟨ha, e, n, sel, col, bal, nc, hev⟩, hd, hcol⟩
    change e = d at hd
    subst e
    change ∀ i l, col i l = !(legs i (π i l)).1.2 at hcol
    obtain ⟨K, hK⟩ := exists_planeLatticeDatum (β := fun i l => (legs i l).1)
      π (ap := ha) hev sel col bal nc hcol
    exact ⟨K, Subtype.ext hK⟩

/-- After fixing local input permutations, the lattice exterior-permutation
index is equivalent to a sorted plane pick over the associated retained
subset. If the lattice family is relabelled by `retainedRelabel` in its
exterior block, the plane pick with exterior permutation `p` corresponds
to the lattice permutation `p⁻¹ * retainedRelabel K`. -/
@[expose] noncomputable def routeBRetainedDatumPickEquiv
    {r m : ℕ} {d src : Fin (r+1) → ℕ} (legs : ∀ i, Fin (d i+2) → SelectedPlaneLeg)
    (π : ∀ i, Equiv.Perm (Fin (d i+2))) (he : ∀ i, Even (d i+2))
    (keep : Fin m ≃ Σ i, Fin (src i))
    (hkeep : ∀ i, StrictMono (fun k => keep.symm ⟨i,k⟩))
    (retainedRelabel : ∀ K : NativePositionRetainedSubset (fun i => d i+2)
      (fun i l => (legs i l).1), Equiv.Perm (Fin K.degree)) :
    (Σ K : NativePositionRetainedSubset (fun i => d i+2) (fun i l => (legs i l).1),
      FiniteWindowRetainedPickFibre K) ≃
      Σ a : {a : JetKernelOneStepColorDatum (r+1) // ∃ h : a.degree = d,
        ∀ i l, a.color i (Fin.cast (congrArg (· + 2) (congrFun h i).symm) l) =
          !(legs i (π i l)).1.2}, Equiv.Perm (Fin a.val.external) := by
  refine Equiv.sigmaCongr (routeBRetainedDatumFibreEquiv legs π he) fun K => ?_
  change FiniteWindowRetainedPickFibre K ≃ Equiv.Perm (Fin (planeLatticeDatum K π he).external)
  calc
    FiniteWindowRetainedPickFibre K ≃ Equiv.Perm (Fin K.degree) :=
      (finiteWindowRetainedPickFibreEquiv he (fun i => by omega) legs K keep hkeep).symm
    _ ≃ Equiv.Perm (Fin K.degree) :=
      (Equiv.inv _).trans (Equiv.mulRight (retainedRelabel K))
    _ ≃ Equiv.Perm (Fin (planeLatticeDatum K π he).external) :=
      (finCongr (planeLatticeDatum_external K π he).symm).permCongr

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

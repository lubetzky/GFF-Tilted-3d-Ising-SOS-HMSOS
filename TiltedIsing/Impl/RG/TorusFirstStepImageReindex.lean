-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepImagePatternFibre
public import TiltedIsing.Impl.RG.TorusFirstStepImageJointIndex
public import TiltedIsing.Impl.RG.TorusFirstStepImageIdentification
import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesSignedNorm

/-! # Transport of the regular BBF summands to planar lifts -/

public section

open scoped BigOperators Classical

namespace TiltedIsing.Impl.RG

open Lozenge Grassmann

/-- Reindex the regular image sum by ordered planar lifts and relative output
lifts, retaining the principal determinant and the marked closing line.
The quotient closing condition is automatic for a period shift. Planar
closing keeps precisely the zero-discrepancy summands. -/
theorem torusFirstStep_patternJointImage_hasSum_of_closing
    (T : RGTorusShape) {r d k : ℕ} (P : Fin (r + 1) → RGPlanarPattern)
    (hinj : ∀ v, Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
      (torusFirstTreesLiftChart (rgPlanarPatternSupportFinset (P v)) : Set HexCoord))
    {parent : Fin r → Fin (r + 1)} (R : FirstTreeTopologicalRelabelling parent)
    (owner : Fin (d + 1) → Fin (r + 1))
    (treeForward : Fin r → Bool) (externalForward : Fin (d + 1) → Bool) :
    let Γ := rgPeriodLattice T.basis
    let e := (torusFirstStep_patternJointImageEquiv T P hinj R owner treeForward externalForward).prodCongr
      (Equiv.refl (TorusFirstStepMinorImageIndex Γ k))
    ∀ (image : ((Fin r → Γ) × (Fin (d + 1) → Γ)) × TorusFirstStepMinorImageIndex Γ k → ℂ)
      (torus bulk : ℂ),
    HasSum image torus →
    HasSum (fun i => if torusFirstStepMinorClosing i.2 = 0 then image (e i) else 0) bulk →
    HasSum (fun i => if (torusFirstStepMinorClosing i.2 : HexCoord ⧸ Γ) = 0
      then image (e i) else 0) torus ∧
    HasSum (fun i => if torusFirstStepMinorClosing i.2 = 0 then image i else 0) bulk ∧
    (∀ i, torusFirstStepMinorClosing i.2 = 0 →
      (if (torusFirstStepMinorClosing i.2 : HexCoord ⧸ Γ) = 0 then image (e i) else 0) =
        (if torusFirstStepMinorClosing i.2 = 0 then image (e i) else 0)) := by
  intro Γ e image torus bulk ht hb
  have hclose (z : TorusFirstStepMinorImageIndex Γ k) :
      (torusFirstStepMinorClosing z : HexCoord ⧸ Γ) = 0 := by
    apply (QuotientAddGroup.eq_zero_iff _).2
    rcases z with z | ⟨ij, γ⟩
    · exact Γ.zero_mem
    · exact γ.property
  refine ⟨?_, ?_, fun i hi => by rw [ite_eq_left (hclose i.2), ite_eq_left hi]⟩
  · simpa only [hclose, ite_true, Function.comp_def] using (e.hasSum_iff.mpr ht)
  · apply e.hasSum_iff.mp
    exact hb

/-- Distinct planar occurrences can coincide after quotient projection.
In this case the already extracted torus exterior sign is zero, whereas
the planar ordering sign is a unit. The completed exterior extraction
therefore does not commute with taking individual output lifts. -/
theorem torusFirstStep_projectedExteriorSign_zero_of_collision
    [LinearOrder FieldOccurrence] (T : RGTorusShape) {n : ℕ}
    (x : Fin (n + 2) → HexVertex) (hx : Function.Injective x)
    {i j : Fin (n + 2)} (hij : i ≠ j)
    (hproj : quotientHex (rgPeriodLattice T.basis) (x i) =
      quotientHex (rgPeriodLattice T.basis) (x j)) :
    let k := fun a => torusFirstStepImageSiteIndex T
      ((x a).1 : HexCoord ⧸ rgPeriodLattice T.basis) (x a).2
    let U := Finset.univ.image k
    (monomialBasis (torusFirstStepSiteCount T)).coord U
        (ExteriorAlgebra.ιMulti ℂ (n + 2) (fun a => Pi.single (k a) 1)) = 0 ∧
      ‖initialEndpoint_orderingSign (firstTreePlanarOccurrence ∘ x)‖ = 1 := by
  intro k U
  have hk : ¬ Function.Injective k := by
    intro h
    apply hij
    apply h
    have hp := congrArg Prod.fst hproj
    have hb := congrArg Prod.snd hproj
    change ((x i).1 : HexCoord ⧸ rgPeriodLattice T.basis) = ↑(x j).1 at hp
    change (x i).2 = (x j).2 at hb
    change torusFirstStepImageSiteIndex T ↑(x i).1 (x i).2 =
      torusFirstStepImageSiteIndex T ↑(x j).1 (x j).2
    rw [hp, hb]
  have hword : ExteriorAlgebra.ιMulti ℂ (n + 2) (fun a => Pi.single (k a) 1) =
      (0 : Algebra (torusFirstStepSiteCount T)) := by
    apply ExteriorAlgebra.ιMulti_eq_zero_of_not_inj
    intro h
    exact hk (fun _ _ hkl => h (congrArg (fun b => Pi.single b (1 : ℂ)) hkl))
  have ho : Function.Injective firstTreePlanarOccurrence := by
    rintro ⟨a, u⟩ ⟨b, v⟩ he
    have ha : a = b := by
      have h := congrArg Prod.snd he
      simpa [firstTreePlanarOccurrence, selectedPatchFourierCoord, Prod.ext_iff] using h
    subst b
    cases u <;> cases v <;> simp_all [firstTreePlanarOccurrence]
  obtain ⟨σ, hσ⟩ := initialEndpoint_orderingSign_isSign _ (ho.comp hx)
  refine ⟨by rw [hword, map_zero], ?_⟩
  rw [hσ]
  exact firstTree_unitSign_norm σ.sign

/-- Two equal nonroot quotient legs of the same colour cancel in the
signed bulk periodization. The cancellation exchanges their two lifts
and keeps every planar tuple weight and the twist product. -/
theorem torusFirstStep_imageBulkRow_eq_zero_of_repeatedTail
    [LinearOrder FieldOccurrence] (Γ : AddSubgroup HexCoord)
    (K : Finset FieldOccurrence → ℂ) {n : ℕ}
    (τ : (Fin (n + 2) → Bool) → Fin (n + 1) → AddChar Γ ℂ)
    (q : TorusFirstStepImageRow Γ n) {i j : Fin (n + 1)}
    (hij : i ≠ j) (hx : q.2 i = q.2 j) (hb : q.1 i.succ = q.1 j.succ)
    (hτ : τ q.1 i = τ q.1 j) :
    torusFirstStepImageBulkRow Γ K n τ q = 0 := by
  let σ := Equiv.swap i j
  let e : (Fin (n + 1) → Γ) ≃ (Fin (n + 1) → Γ) :=
    { toFun := fun γ => γ ∘ σ
      invFun := fun γ => γ ∘ σ
      left_inv := by intro γ; funext k; simp [σ]
      right_inv := by intro γ; funext k; simp [σ] }
  let pos (γ : Fin (n + 1) → Γ) : Fin (n + 2) → HexCoord :=
    Fin.cons 0 (finiteVolumeRelativeImageEquiv Γ (Fin (n + 1)) (q.2, γ))
  let v γ (k : Fin (n + 2)) := firstTreePlanarOccurrence (pos γ k, q.1 k)
  let phase (γ : Fin (n + 1) → Γ) := ∏ k, τ q.1 k (γ k)
  let f γ := phase γ * initialEndpoint_orderedSupport K (v γ)
  have hswap {Y : Type} (g : Fin (n + 1) → Y) (h : g i = g j) (k : Fin (n + 1)) :
      g (σ k) = g k := by
    by_cases hi : k = i
    · subst k
      simpa [σ] using h.symm
    · by_cases hj : k = j
      · subst k
        simpa [σ] using h
      · simp [σ, Equiv.swap_apply_of_ne_of_ne hi hj]
  have hphase (γ : Fin (n + 1) → Γ) : phase (e γ) = phase γ := by
    unfold phase
    calc
      (∏ k, τ q.1 k ((e γ) k)) = ∏ k, τ q.1 (σ k) (γ (σ k)) := by
        apply Finset.prod_congr rfl
        intro k _
        rw [hswap (τ q.1) hτ k]
        rfl
      _ = _ := Equiv.prod_comp σ (fun k => τ q.1 k (γ k))
  have hpos (γ : Fin (n + 1) → Γ) (k : Fin (n + 1)) :
      pos (e γ) k.succ = pos γ (σ k).succ := by
    change infraredTorusImageEquiv Γ (q.2 k, γ (σ k)) =
      infraredTorusImageEquiv Γ (q.2 (σ k), γ (σ k))
    rw [hswap q.2 hx k]
  have hv (γ : Fin (n + 1) → Γ) :
      v (e γ) = v γ ∘ Equiv.swap i.succ j.succ := by
    funext k
    refine Fin.cases ?_ (fun l => ?_) k
    · have hi : (0 : Fin (n + 2)) ≠ i.succ := i.succ_ne_zero.symm
      have hj : (0 : Fin (n + 2)) ≠ j.succ := j.succ_ne_zero.symm
      simp [v, pos, Equiv.swap_apply_of_ne_of_ne hi hj]
    · have hs : Equiv.swap i.succ j.succ l.succ = (σ l).succ := by
        by_cases hi : l = i
        · subst l
          simp [σ]
        · by_cases hj : l = j
          · subst l
            simp [σ]
          · simp [σ, Equiv.swap_apply_of_ne_of_ne hi hj,
              Equiv.swap_apply_of_ne_of_ne ((Fin.succ_injective _).ne hi)
                ((Fin.succ_injective _).ne hj)]
      simp only [Function.comp_apply, hs, v, hpos, hswap (fun a => q.1 a.succ) hb l]
  have hneg (γ : Fin (n + 1) → Γ) : f (e γ) = -f γ := by
    unfold f
    rw [hphase, hv, initialEndpoint_orderedSupport_swap _ _ _ _
      ((Fin.succ_injective _).ne hij), mul_neg]
  have he : (∑' γ, f γ) = -(∑' γ, f γ) := by
    calc
      _ = ∑' γ, f (e γ) := e.tsum_eq f |>.symm
      _ = _ := by simp only [hneg, tsum_neg]
  change (∑' γ, f γ) = 0
  exact CharZero.eq_neg_self_iff.mp he

end TiltedIsing.Impl.RG

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionLiftedForest
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionMatchedReceivingJet

/-! # Physical receiving jets in the common pinned UV section -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Grassmann Lozenge Transfer Weak51
open scoped Matrix

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => Pt ⧸ Γ[T]
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- A native image address at a specified emitted colour. -/
abbrev UVTaggedPhysicalReceivingAddress {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (c : Fin 2) :=
  {a : Fin (2 * G.sitePairs) × Γ[T] // (G.sites a.1).2 = decide (c = 0)}

/-- The fixed-root lift on one native physical receiving address. -/
@[expose] noncomputable def uvTaggedPhysicalReceivingLiftEquiv
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (root : HexCoord) (c : Fin 2) : UVTaggedPhysicalReceivingAddress G c ≃ Pt :=
  let e : UVTaggedPhysicalReceivingAddress G c ≃ X[T] × Γ[T] :=
    { toFun := fun a => ((G.sites a.val.1).1, a.val.2)
      invFun := fun a => ⟨(G.sites.symm (a.1, decide (c = 0)), a.2), by simp⟩
      left_inv := by
        intro a
        apply Subtype.ext
        have ha : ((G.sites a.val.1).1, decide (c = 0)) = G.sites a.val.1 :=
          Prod.ext rfl a.property.symm
        change (G.sites.symm _, a.val.2) = a.val
        rw [ha, Equiv.symm_apply_apply]
      right_inv := by intro a; simp }
  e.trans ((physicalT3OuterSiteLiftEquiv T c (physicalT3UVMatchedSiteLift T root)
    (physicalT3_uvMatchedSiteLift_project T root)).trans torusFirstStepModeCoordinates.toEquiv)

/-- The forward map uses the original site and original image. -/
theorem uvTaggedPhysicalReceivingLiftEquiv_apply
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (root : HexCoord) (c : Fin 2) (a : UVTaggedPhysicalReceivingAddress G c) :
    uvTaggedPhysicalReceivingLiftEquiv G root c a =
      torusFirstStepModeCoordinates (physicalT3OuterSiteLiftEquiv T c
        (physicalT3UVMatchedSiteLift T root) (physicalT3_uvMatchedSiteLift_project T root)
        ((G.sites a.val.1).1, a.val.2)) := rfl

private theorem prod_eq_of_opposite_pairs {ι R : Type*} [Fintype ι] [CommMonoid R]
    (c : ι → Fin 2) (A B : ι → R)
    (hc : (Finset.univ.filter fun i => c i = 0).card =
      (Finset.univ.filter fun i => c i ≠ 0).card)
    (h : ∀ i j, c i ≠ 0 → c j = 0 → A i * A j = B i * B j) :
    (∏ i, A i) = ∏ i, B i := by
  classical
  let L := {i // c i ≠ 0}
  let R' := {i // c i = 0}
  have hc' : Fintype.card L = Fintype.card R' := by
    simpa only [L, R', Fintype.card_subtype] using hc.symm
  let e := Fintype.equivOfCardEq hc'
  have split (f : ι → R) : (∏ i, f i) = (∏ i : L, f i.val) * ∏ j : R', f j.val := by
    exact (Fintype.prod_subtype_mul_prod_subtype (fun i => c i = 0) f).symm.trans (mul_comm _ _)
  rw [split A, split B, ← e.prod_comp (fun j => A j.val),
    ← e.prod_comp (fun j => B j.val), ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => h i.val (e i).val i.property (e i).property

/-- The plane reciprocal column at a zero-jet endpoint and a specified
ordered test component. The colour condition is the native one on that
component. The outer kernel and its field unit are those of the plane
section in the physical parent readout. -/
@[expose] noncomputable def uvTaggedPlaneReceivingColumnJet
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (unit : ℂ)
    {V : Finset Pt} {m : ℕ} (ix : Fin m ≃ JetLeg × V)
    (u : Fin 4 → JetLeg × Q[T]) (j : Fin 4) (c : Fin 2)
    (s : Pt) (x : V) (n : ℕ) : Polynomial ℂ :=
  let α := (u j).1.1
  let black := decide (c = 1)
  let ω := infraredLabelFlavor α
  let f := firstIntegrationExternalKernel cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.val) 0
  let emit := (uvQuarticSiteReadoutMap G u).comp
    ((G.projection (physicalNativeShellChart (movingNativeChart O)) 0).comp
      (vacuumPlanarSpatial_gridEmit G O V ix))
  let K := physicalT3NeumannInsertion (vacuumPlanarSpatial_sectionCutoffMatrix O 0 V ix)
    (vacuumPlanarSpatial_windowCompensator (sourceFastSetup S.family S.member) V ix) black
  if α = (if black then jetBlackLabel ω else jetWhiteLabel ω) then
    Polynomial.C ((if black then unit * f (s - x.val) else unit⁻¹ * f (x.val - s)) *
      vacuumPlanarSpatial_jetPhase O.shell.p α x.val) *
      uvCompensatorJet n (fun k =>
        ((K ^ k) *ᵥ fun a => emit (vacuumPlanarSpatial_jetGenerator ix (ix a)) j)
          (ix.symm ((α, JetMultiIndex.zero), x)))
  else 0

/-- At four fixed lifted addresses, the product of the principal native
receiving jets is the product of the physical plane columns, with a gauge
at each original fast occurrence. The order of the test is arbitrary.
In particular this is an equality before summing over permutations,
and holds when the original image mask keeps only one permutation. -/
theorem uvTaggedPhysicalQuartet_principalProduct_eq_plane
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) {r : ℝ} (hr : r ≠ 0) (root : HexCoord)
    (p : Fin 4 → Fin (Fintype.card X[T]) × Fin 2)
    (hbal : (Finset.univ.filter fun i => (p i).2 = 0).card =
      (Finset.univ.filter fun i => (p i).2 ≠ 0).card)
    {V : Finset Pt} {m : ℕ} (ix : Fin m ≃ JetLeg × V)
    (u : Fin 4 → JetLeg × Q[T]) (σ : Equiv.Perm (Fin 4))
    (x : Fin 4 → V) (n : ℕ) {unit : ℂ} (hunit : unit ≠ 0) :
    let o := physicalT3UVMatchedSiteLift T root
    let s i := o (rgBerezinCoordinateIndex T (p i).1)
    let a i := ((uvTaggedPhysicalReceivingLiftEquiv G root (p i).2).symm (x i).val).val
    let gauge i := if (p i).2 = 0 then torusFirstTreesBlackSiteGauge G.twist (s i)
      else torusFirstTreesWhiteSiteGauge G.twist (s i)
    (∏ i, (uvTaggedLiftedReceivingJets G S O cut r root (p i).1 (G.sites (a i).1).1 (a i).2
      (p i).2 (u (σ i)).1.1 (u (σ i)).2 n ix).1) =
      Polynomial.C (∏ i, gauge i) * ∏ i,
        uvTaggedPlaneReceivingColumnJet G S O cut unit ix u (σ i) (p i).2
          (torusFirstStepModeCoordinates (s i)) (x i) n := by
  classical
  intro o s a gauge
  let c i := (p i).2
  let black i := decide (c i = 1)
  let α i := (u (σ i)).1.1
  let ω i := infraredLabelFlavor (α i)
  let ok i := α i = (if black i then jetBlackLabel (ω i) else jetWhiteLabel (ω i))
  let z i := physicalT3OuterSiteLiftEquiv T (c i) o (physicalT3_uvMatchedSiteLift_project T root)
    ((G.sites (a i).1).1, (a i).2)
  let R := torusFirstStepModeCoordinates
  have hx (i : Fin 4) : R (z i) = (x i).val :=
    (uvTaggedPhysicalReceivingLiftEquiv G root (c i)).apply_symm_apply (x i).val
  have hpos i : R (z i) ∈ V := hx i ▸ (x i).property
  let torus i := (uvTaggedLiftedReceivingJets G S O cut r root (p i).1 (G.sites (a i).1).1 (a i).2
      (c i) (α i) (u (σ i)).2 n ix).1
  let plane i := uvTaggedPlaneReceivingColumnJet G S O cut unit ix u (σ i) (c i) (R (s i)) (x i) n
  change (∏ i, torus i) = Polynomial.C (∏ i, gauge i) * ∏ i, plane i
  have hcolour (i : Fin 4) : (if black i then (1 : Fin 2) else 0) = c i := by
    have hh (j : Fin 2) : (if decide (j = 1) then (1 : Fin 2) else 0) = j := by fin_cases j <;> decide
    exact hh (c i)
  by_cases hok : ∀ i, ok i
  · let A := physicalNativeShellChart (movingNativeChart O)
    let emit := (uvQuarticSiteReadoutMap G u).comp ((G.projection A 0).comp
      (vacuumPlanarSpatial_gridEmit G O V ix))
    let K := physicalT3NeumannInsertion (vacuumPlanarSpatial_sectionCutoffMatrix O 0 V ix)
      (vacuumPlanarSpatial_windowCompensator (sourceFastSetup S.family S.member) V ix)
    let jet i := uvCompensatorJet n (fun k =>
      ((K (black i) ^ k) *ᵥ fun a => emit (vacuumPlanarSpatial_jetGenerator ix (ix a)) (σ i))
        (ix.symm ((α i, JetMultiIndex.zero), x i)))
    let f := firstIntegrationExternalKernel cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.val) 0
    let U i := (absoluteSitePhase (G.flavorTwist O) (α i) (R (z i)))⁻¹ *
      physicalT3OuterSiteLine cut G.twist r (c i) (s i) (z i) (0 : Γ[T])
    let P i := (if black i then unit * f (R (s i) - (x i).val)
      else unit⁻¹ * f ((x i).val - R (s i))) * vacuumPlanarSpatial_jetPhase O.shell.p (α i) (x i).val
    have hp i : plane i = Polynomial.C (P i) * jet i := by
      exact ite_eq_left (hok i)
    have ht i : torus i = Polynomial.C (U i) * jet i := by
      have hh := And.intro (hpos i) (hok i)
      dsimp only [torus, uvTaggedLiftedReceivingJets]
      rw [ite_eq_left hh]
      have hmem : R (physicalT3OuterSiteLiftEquiv T (if black i then 1 else 0) o
          (physicalT3_uvMatchedSiteLift_project T root) ((G.sites (a i).1).1, (a i).2)) ∈ V := by
        rw [hcolour]
        exact hpos i
      have hterm (k : ℕ) : (uvTaggedLiftedReceivingTerms G S O cut r root (p i).1
          (G.sites (a i).1).1 (a i).2 (black i) (ω i) (u (σ i)).2 k ix).1 =
          U i * (((K (black i) ^ k) *ᵥ
            fun a => emit (vacuumPlanarSpatial_jetGenerator ix (ix a)) (σ i))
              (ix.symm ((α i, JetMultiIndex.zero), x i))) := by
        have he := uvTaggedLiftedReceivingTerms_principal_eq_planeSiteReadout G S O cut r root
          (p i).1 (G.sites (a i).1).1 (a i).2 (black i) (ω i) k ix u (σ i) hmem (hok i)
        dsimp only at he
        have hl : α i = (if black i then jetBlackLabel (ω i) else jetWhiteLabel (ω i)) := hok i
        simp only [hcolour i] at he
        rw [← hl] at he
        change _ = U i * _ at he
        have hs : (⟨R (z i), hpos i⟩ : V) = x i := Subtype.ext (hx i)
        rw [hs] at he
        exact he
      simp only [jet, uvCompensatorJet, Finset.mul_sum, Polynomial.C_mul_monomial]
      exact Finset.sum_congr rfl fun k _ => congrArg (Polynomial.monomial k.val) (hterm k.val)
    have hpair (i j : Fin 4) (hi : c i ≠ 0) (hj : c j = 0) :
        U i * U j = (gauge i * P i) * (gauge j * P j) := by
      have hi' : c i = 1 := Fin.eq_one_of_ne_zero (c i) hi
      have hb : black i = true := by simp [black, hi']
      have hw : black j = false := by simp [black, hj]
      have hbi : α i = jetBlackLabel (ω i) := by simpa only [ok, hb, ite_true] using hok i
      have hwj : α j = jetWhiteLabel (ω j) := by simpa only [ok, hw, Bool.false_eq_true, ite_false] using hok j
      have hp := uvTaggedReceiving_patchPair_mul_eq_plane G O cut hr
        (s i) (s j) (z i) (z j) (ω i) (ω j) hunit
      dsimp only at hp
      simpa only [U, gauge, P, f, hi, hj, hi', hb, hw, ite_true, ite_false, Bool.false_eq_true,
        hbi, hwj, R, hx, c, show (1 : Fin 2) ≠ 0 by decide] using hp
    have hu := prod_eq_of_opposite_pairs c U (fun i => gauge i * P i) hbal hpair
    simp only [ht, hp, Finset.prod_mul_distrib, ← map_prod, hu, map_mul, mul_assoc]
  · obtain ⟨i, hi⟩ := not_forall.mp hok
    have ht : torus i = 0 := by
      dsimp only [torus, uvTaggedLiftedReceivingJets]
      rw [ite_eq_right (show ¬ (R (z i) ∈ V ∧ ok i) from fun h => hi h.2)]
    have hp : plane i = 0 := ite_eq_right hi
    rw [Finset.prod_eq_zero (Finset.mem_univ i) ht, Finset.prod_eq_zero (Finset.mem_univ i) hp,
      mul_zero]

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

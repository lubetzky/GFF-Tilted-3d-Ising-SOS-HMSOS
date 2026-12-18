-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.PhysicalInterfaceBand
public import TiltedIsing.Impl.Interface.ContactTranslation
public import TiltedIsing.Impl.Interface.ProjectionQuotientArea

/-! # Actual contact weights under vertical translation
the proof of Proposition 6.19 [`prop:physical-interface-law`]. No planar-coupling field is used.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.Sos
noncomputable section
open scoped Classical

private def quotientEqEquiv {G H : AddSubgroup Cube} (h : G = H) :
    Cube ⧸ G ≃ Cube ⧸ H := by rw [← h]

private theorem quotientEqEquiv_mk_add {G H : AddSubgroup Cube} (h : G = H)
    (c d : Cube) : quotientEqEquiv h (QuotientAddGroup.mk (c+d)) =
      quotientEqEquiv h (QuotientAddGroup.mk c) + QuotientAddGroup.mk d := by
  subst H
  exact QuotientAddGroup.mk_add G c d

/-- Forgetting occupied sides does not increase the actual plaquette area. -/
theorem physicalInterfaceContactFaces_card_le {C₀ : ℕ} (U : InterfacePerturbation C₀)
    {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
    (M : TorusTiling n Θ₁ Θ₂) (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
    (σ : PeriodicTorusSurface n Θ₁ Θ₂) :
    (interfacePhysicalContactFaces U hn M hM σ).card ≤ TiltedIsing.isingEnergy n σ.1 := by
  have hf := interfaceQuotientFaces_finite_area n Θ₁ Θ₂ σ.2.choose σ.1 σ.2.choose_spec
  have hi := Set.ncard_image_le (f := fun q => interfacePhysicalPlaquetteEquiv U hn M hM q.1) hf.1
  rw [← coe_interfacePhysicalContactFaces, Set.ncard_coe_finset, hf.2] at hi
  exact hi

/-- The source anchored contact estimate on the actual unbounded physical surface,
the proof of Proposition 6.19 [`prop:physical-interface-law`]. Only the norm field of the perturbation is used. -/
theorem physicalInterfaceContactEnergy_bound {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (β : ℝ) (hβ : U.threshold ≤ β) {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
    (M : TorusTiling n Θ₁ Θ₂) (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
    (σ : PeriodicTorusSurface n Θ₁ Θ₂) :
    |(interfaceContactFunctional U.family β (interfacePhysicalContactWorld U hn M)).U
      (interfacePhysicalContactFaces U hn M hM σ)| ≤
        (TiltedIsing.isingEnergy n σ.1 : ℝ) * (U.normC * Real.exp (-U.normc * β)) := by
  let I := interfacePhysicalContactFaces U hn M hM σ
  have hb := (interfaceContactVariation U.family U.normC U.normc U.threshold
    U.normC_pos U.normc_pos U.threshold_pos U.contactNorm β hβ
    (interfacePhysicalContactWorld U hn M) (fun _ => True) (fun _ => True) I I).1
  have he : restrictedContactEnergy U.family β (interfacePhysicalContactWorld U hn M)
      (fun _ => True) I = (interfaceContactFunctional U.family β
        (interfacePhysicalContactWorld U hn M)).U I := by
    simp [restrictedContactEnergy, restrictedContactTerm, interfaceContactFunctional]
  rw [he] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast physicalInterfaceContactFaces_card_le U hn M hM σ) (mul_nonneg U.normC_pos.le (Real.exp_pos _).le))

/-- The actual perturbed weight is dominated by the source shifted-temperature
unperturbed weight, the proof of Proposition 6.19 [`prop:physical-interface-law`]. -/
theorem physicalInterfacePerturbedWeight_le {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (β : ℝ) (hβ : U.threshold ≤ β) {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
    (M : TorusTiling n Θ₁ Θ₂) (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
    (I : UnboundedBubbleFreeInterface n Θ₁ Θ₂) :
    interfacePerturbedWeight U β hn M hM I ≤
      ENNReal.ofReal (Real.exp ((U.normC * Real.exp (-U.normc * β)) * torusArea n Θ₁ Θ₂)) *
      ENNReal.ofReal (Real.exp (-(β-U.normC * Real.exp (-U.normc * β)) *
        ((TiltedIsing.isingEnergy n I.1 : ℝ) - torusArea n Θ₁ Θ₂))) := by
  unfold interfacePerturbedWeight
  have hb := (le_abs_self _).trans (physicalInterfaceContactEnergy_bound U β hβ hn M hM
    I.periodicSurface)
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  change -β * ((TiltedIsing.isingEnergy n I.1 : ℝ) - torusArea n Θ₁ Θ₂) +
    (interfaceContactFunctional U.family β (interfacePhysicalContactWorld U hn M)).U
      (interfacePhysicalContactFaces U hn M hM I.periodicSurface) ≤ _
  change _ ≤ (TiltedIsing.isingEnergy n I.1 : ℝ) *
    (U.normC * Real.exp (-U.normc * β)) at hb
  linarith

/-- The physical contact carrier intertwines actual cubic translations. -/
theorem physicalInterfacePlaquetteEquiv_translate {C₀ : ℕ} (U : InterfacePerturbation C₀)
    {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
    (M : TorusTiling n Θ₁ Θ₂) (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
    (c d : Cube) (j : Fin 3) :
    U.contactPlaquetteEquiv (interfacePhysicalContactWorld U hn M) d
      (interfacePhysicalPlaquetteEquiv U hn M hM (QuotientAddGroup.mk c,j)) =
        interfacePhysicalPlaquetteEquiv U hn M hM (QuotientAddGroup.mk (c+d),j) := by
  let s := U.sectorEquiv.symm (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M)
  have hp : (U.sectorEquiv s).periodLattice =
      quotientPhysicalPeriods (tiltedTorusQuotientCarrier n Θ₁ Θ₂) := by
    simpa [s] using interfacePhysicalSector_periodLattice hn M hM
  have hmap (a : PhysicalQuotientCarrier (tiltedTorusQuotientCarrier n Θ₁ Θ₂) × Fin 3) :
      interfacePhysicalPlaquetteEquiv U hn M hM a =
        (U.auxiliaryPlaquetteEquiv s).symm (a.2, quotientEqEquiv hp.symm a.1) := rfl
  rw [hmap, hmap]
  change (U.auxiliaryPlaquetteEquiv s).symm
      (((U.auxiliaryPlaquetteEquiv s) ((U.auxiliaryPlaquetteEquiv s).symm
        (j,quotientEqEquiv hp.symm (QuotientAddGroup.mk c)))).1,
       ((U.auxiliaryPlaquetteEquiv s) ((U.auxiliaryPlaquetteEquiv s).symm
        (j,quotientEqEquiv hp.symm (QuotientAddGroup.mk c)))).2 + QuotientAddGroup.mk d) = _
  rw [(U.auxiliaryPlaquetteEquiv s).apply_symm_apply
    (j,quotientEqEquiv hp.symm (QuotientAddGroup.mk c))]
  exact congrArg (fun z => (U.auxiliaryPlaquetteEquiv s).symm (j,z))
    (quotientEqEquiv_mk_add hp.symm c d).symm

/-- The contact-face carrier transported between matching references is the same carrier on
their common physical cylinder. -/
theorem physicalInterfaceContactFaces_sameCylinder {C₀ : ℕ}
    (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
    (M M' : TorusTiling n Θ₁ Θ₂) (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
    (hM' : M' ∈ gammaCompatible n Θ₁ Θ₂) (σ : PeriodicTorusSurface n Θ₁ Θ₂) :
    (interfacePhysicalContactFaces U hn M hM σ).map
      (interfaceSameCylinderPlaquetteEquiv U.family U.sectorEquiv
        U.auxiliaryPlaquetteEquiv
        (U.sectorEquiv.symm (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M))
        (U.sectorEquiv.symm (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M'))
        (by
          simpa using
            ((interfacePhysicalSector_periodLattice hn M hM).trans
              (interfacePhysicalSector_periodLattice hn M' hM').symm))).toEmbedding =
    interfacePhysicalContactFaces U hn M' hM' σ := by
  have hpS : (U.sectorEquiv (U.sectorEquiv.symm
      (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M))).periodLattice =
      quotientPhysicalPeriods (tiltedTorusQuotientCarrier n Θ₁ Θ₂) := by
    simpa using interfacePhysicalSector_periodLattice hn M hM
  have hpS' : (U.sectorEquiv (U.sectorEquiv.symm
      (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M'))).periodLattice =
      quotientPhysicalPeriods (tiltedTorusQuotientCarrier n Θ₁ Θ₂) := by
    simpa using interfacePhysicalSector_periodLattice hn M' hM'
  have hperiod :
      (U.sectorEquiv (U.sectorEquiv.symm (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M))).periodLattice =
        (U.sectorEquiv (U.sectorEquiv.symm (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M'))).periodLattice :=
    hpS.trans hpS'.symm
  have hcomposite : hpS.symm.trans hperiod = hpS'.symm := by
    apply Subsingleton.elim
  have hquot : (interfaceCylinderPeriodEquiv hpS.symm).trans
      (interfaceCylinderPeriodEquiv hperiod) = interfaceCylinderPeriodEquiv hpS'.symm := by
    rw [interfaceCylinderPeriodEquiv_trans, hcomposite]
  have hquotFun :
      (fun z => (interfaceCylinderPeriodEquiv hpS.symm).trans
        (interfaceCylinderPeriodEquiv hperiod) z) =
      (fun z => interfaceCylinderPeriodEquiv hpS'.symm z) :=
    congrArg (fun e => e.toFun) hquot
  have hphysmapM
      (q : PhysicalQuotientCarrier (tiltedTorusQuotientCarrier n Θ₁ Θ₂) × Fin 3) :
      interfacePhysicalPlaquetteEquiv U hn M hM q =
        (U.auxiliaryPlaquetteEquiv
          (U.sectorEquiv.symm (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M))).symm
            (q.2, interfaceCylinderPeriodEquiv hpS.symm q.1) := by
    rfl
  have hphysmapM'
      (q : PhysicalQuotientCarrier (tiltedTorusQuotientCarrier n Θ₁ Θ₂) × Fin 3) :
      interfacePhysicalPlaquetteEquiv U hn M' hM' q =
        (U.auxiliaryPlaquetteEquiv
          (U.sectorEquiv.symm (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M'))).symm
            (q.2, interfaceCylinderPeriodEquiv hpS'.symm q.1) := by
    rfl
  have hface (q : QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)) :
      interfaceSameCylinderPlaquetteEquiv U.family U.sectorEquiv
          U.auxiliaryPlaquetteEquiv
          (U.sectorEquiv.symm (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M))
          (U.sectorEquiv.symm (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M')) hperiod
        (interfacePhysicalPlaquetteEquiv U hn M hM q.1) =
        interfacePhysicalPlaquetteEquiv U hn M' hM' q.1 := by
    rcases q.1 with ⟨c, j⟩
    induction c using Quotient.inductionOn with
    | h x =>
      rw [hphysmapM (⟦x⟧, j), hphysmapM' (⟦x⟧, j)]
      apply (U.auxiliaryPlaquetteEquiv
        (U.sectorEquiv.symm (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M'))).injective
      simp only [interfaceSameCylinderPlaquetteEquiv, Equiv.trans_apply,
        Equiv.apply_symm_apply]
      apply Prod.ext
      · rfl
      · exact congrFun hquotFun (QuotientAddGroup.mk x)
  apply Finset.ext
  intro p
  constructor
  · intro hp
    rcases Finset.mem_map.mp hp with ⟨q, hq, rfl⟩
    have hqSet : q ∈ (interfacePhysicalContactFaces U hn M hM σ :
        Set (U.family.Plaquette (interfacePhysicalContactWorld U hn M))) :=
      Finset.mem_coe.mpr hq
    rw [coe_interfacePhysicalContactFaces] at hqSet
    change ∃ r, r ∈ interfaceQuotientFaces n Θ₁ Θ₂ σ.1 ∧
      (fun q => interfacePhysicalPlaquetteEquiv U hn M hM q.1) r = q at hqSet
    rcases hqSet with ⟨r, hr, hqr⟩
    subst q
    apply Finset.mem_coe.mpr
    have hmem : interfaceSameCylinderPlaquetteEquiv U.family U.sectorEquiv
        U.auxiliaryPlaquetteEquiv
        (U.sectorEquiv.symm (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M))
        (U.sectorEquiv.symm (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M')) hperiod
        (interfacePhysicalPlaquetteEquiv U hn M hM r.1) ∈
        (interfacePhysicalContactFaces U hn M' hM' σ :
          Set (U.family.Plaquette (interfacePhysicalContactWorld U hn M'))) := by
      rw [coe_interfacePhysicalContactFaces]
      change ∃ r', r' ∈ interfaceQuotientFaces n Θ₁ Θ₂ σ.1 ∧
        (fun q => interfacePhysicalPlaquetteEquiv U hn M' hM' q.1) r' =
          interfaceSameCylinderPlaquetteEquiv U.family U.sectorEquiv
            U.auxiliaryPlaquetteEquiv
            (U.sectorEquiv.symm (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M))
            (U.sectorEquiv.symm (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M')) hperiod
            (interfacePhysicalPlaquetteEquiv U hn M hM r.1)
      exact ⟨r, hr, (hface r).symm⟩
    exact hmem
  · intro hp
    have hpSet : p ∈ (interfacePhysicalContactFaces U hn M' hM' σ :
        Set (U.family.Plaquette (interfacePhysicalContactWorld U hn M'))) :=
      Finset.mem_coe.mpr hp
    rw [coe_interfacePhysicalContactFaces] at hpSet
    change ∃ r, r ∈ interfaceQuotientFaces n Θ₁ Θ₂ σ.1 ∧
      (fun q => interfacePhysicalPlaquetteEquiv U hn M' hM' q.1) r = p at hpSet
    rcases hpSet with ⟨r, hr, hpr⟩
    refine Finset.mem_map.mpr ⟨interfacePhysicalPlaquetteEquiv U hn M hM r.1, ?_, ?_⟩
    · apply Finset.mem_coe.mpr
      have hmem : interfacePhysicalPlaquetteEquiv U hn M hM r.1 ∈
          (interfacePhysicalContactFaces U hn M hM σ :
            Set (U.family.Plaquette (interfacePhysicalContactWorld U hn M))) := by
        rw [coe_interfacePhysicalContactFaces]
        change ∃ r', r' ∈ interfaceQuotientFaces n Θ₁ Θ₂ σ.1 ∧
          (fun q => interfacePhysicalPlaquetteEquiv U hn M hM q.1) r' =
            interfacePhysicalPlaquetteEquiv U hn M hM r.1
        exact ⟨r, hr, rfl⟩
      exact hmem
    · exact (hface r).trans hpr

/-- The actual contact energy of a physical interface is independent of the
compatible matching used to present its common cylinder ( / C5.5). -/
theorem physicalInterfaceContactEnergy_matchingInvariant {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (β : ℝ) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M M' : TorusTiling n Θ₁ Θ₂)
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
    (hM' : M' ∈ gammaCompatible n Θ₁ Θ₂)
    (σ : PeriodicTorusSurface n Θ₁ Θ₂) :
    (interfaceContactFunctional U.family β (interfacePhysicalContactWorld U hn M')).U
      (interfacePhysicalContactFaces U hn M' hM' σ) =
    (interfaceContactFunctional U.family β (interfacePhysicalContactWorld U hn M)).U
      (interfacePhysicalContactFaces U hn M hM σ) := by
  let s := U.sectorEquiv.symm (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M)
  let s' := U.sectorEquiv.symm (interfaceMatchingSectorOf n Θ₁ Θ₂ hn M')
  have hs : U.sectorEquiv s = interfaceMatchingSectorOf n Θ₁ Θ₂ hn M := by
    simp [s]
  have hs' : U.sectorEquiv s' = interfaceMatchingSectorOf n Θ₁ Θ₂ hn M' := by
    simp [s']
  have hp : (U.sectorEquiv s).periodLattice = (U.sectorEquiv s').periodLattice := by
    rw [hs, hs']
    exact (interfacePhysicalSector_periodLattice hn M hM).trans
      (interfacePhysicalSector_periodLattice hn M' hM').symm
  have hfaces :
      (interfacePhysicalContactFaces U hn M hM σ).map
        (interfaceSameCylinderPlaquetteEquiv U.family U.sectorEquiv
          U.auxiliaryPlaquetteEquiv s s' hp).toEmbedding =
        interfacePhysicalContactFaces U hn M' hM' σ := by
    simpa [s, s'] using physicalInterfaceContactFaces_sameCylinder
      U hn M M' hM hM' σ
  calc
    (interfaceContactFunctional U.family β (interfacePhysicalContactWorld U hn M')).U
        (interfacePhysicalContactFaces U hn M' hM' σ) =
      (interfaceContactFunctional U.family β (some s')).U
        ((interfacePhysicalContactFaces U hn M hM σ).map
          (interfaceSameCylinderPlaquetteEquiv U.family U.sectorEquiv
            U.auxiliaryPlaquetteEquiv s s' hp).toEmbedding) := by
          simpa [s', interfacePhysicalContactWorld, hfaces]
    _ = (interfaceContactFunctional U.family β (some s)).U
        (interfacePhysicalContactFaces U hn M hM σ) :=
          interfaceContactEnergy_sameCylinder U β s s' hp
            (interfacePhysicalContactFaces U hn M hM σ)
    _ = (interfaceContactFunctional U.family β (interfacePhysicalContactWorld U hn M)).U
        (interfacePhysicalContactFaces U hn M hM σ) := by
          simp [s, interfacePhysicalContactWorld]

/-- The actual Boltzmann weight is independent of the compatible matching
used to present the same cylinder. -/
theorem physicalInterfacePerturbedWeight_matchingInvariant {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (β : ℝ) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M M' : TorusTiling n Θ₁ Θ₂)
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
    (hM' : M' ∈ gammaCompatible n Θ₁ Θ₂)
    (I : UnboundedBubbleFreeInterface n Θ₁ Θ₂) :
    interfacePerturbedWeight U β hn M' hM' I =
      interfacePerturbedWeight U β hn M hM I := by
  unfold interfacePerturbedWeight
  exact congrArg (fun x : ℝ => ENNReal.ofReal (Real.exp
    (-β * ((TiltedIsing.isingEnergy n I.1 : ℝ) - torusArea n Θ₁ Θ₂) + x)))
      (physicalInterfaceContactEnergy_matchingInvariant U β hn M M' hM hM'
        I.periodicSurface)

/-- Contact faces of a vertically shifted actual periodic surface are the translated faces. -/
theorem physicalInterfaceContactFaces_vertical {C₀ : ℕ} (U : InterfacePerturbation C₀)
    {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
    (M : TorusTiling n Θ₁ Θ₂) (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
    (I : UnboundedBubbleFreeInterface n Θ₁ Θ₂) (k : ℤ) :
    interfacePhysicalContactFaces U hn M hM (physicalInterfaceVerticalAction k I).periodicSurface =
      (interfacePhysicalContactFaces U hn M hM I.periodicSurface).map
        (U.contactPlaquetteEquiv (interfacePhysicalContactWorld U hn M) (0,0,k)).toEmbedding := by
  apply Finset.coe_injective
  simp only [Finset.coe_map, coe_interfacePhysicalContactFaces]
  ext p
  constructor
  · rintro ⟨_,⟨q,hq,rfl⟩,rfl⟩
    let r : OrientedReferenceFace := ((q.1.1+(0,0,-k),q.1.2),q.2)
    have hr : r ∈ orientedReferenceFaces I.1 := by
      simpa [r, orientedReferenceFaces, IsReferencePlaquette,
        UnboundedBubbleFreeInterface.periodicSurface,
        physicalInterfaceVerticalAction_val, interfaceVerticalTranslate, Prod.add_def,
        add_assoc, add_comm, add_left_comm, add_neg_cancel_left] using hq
    refine ⟨interfacePhysicalPlaquetteEquiv U hn M hM
      (QuotientAddGroup.mk r.1.1,r.1.2), ⟨quotientOrientedFace _ r,⟨r,hr,rfl⟩,rfl⟩, ?_⟩
    change U.contactPlaquetteEquiv _ _
      (interfacePhysicalPlaquetteEquiv U hn M hM (QuotientAddGroup.mk r.1.1,r.1.2)) = _
    rw [physicalInterfacePlaquetteEquiv_translate]
    simp [r, quotientOrientedFace, Prod.add_def, add_assoc]
  · rintro ⟨_,⟨_,⟨q,hq,rfl⟩,rfl⟩,rfl⟩
    let r : OrientedReferenceFace := ((q.1.1+(0,0,k),q.1.2),q.2)
    have hr : r ∈ orientedReferenceFaces (physicalInterfaceVerticalAction k I).1 := by
      have hc : (q.1.1+(0,0,k))+(0,0,-k) = q.1.1 := by
        ext <;> simp [Prod.add_def]
      have hu : ((q.1.1+(0,0,k))+TiltedIsing.unitVec q.1.2)+(0,0,-k) =
          q.1.1+TiltedIsing.unitVec q.1.2 := by
        have : ((0,0,-k) : Cube) = -((0,0,k) : Cube) := by ext <;> simp
        rw [this]
        abel
      change I.1 ((q.1.1+(0,0,k))+(0,0,-k)) ≠
        I.1 (((q.1.1+(0,0,k))+TiltedIsing.unitVec q.1.2)+(0,0,-k)) ∧
          I.1 ((q.1.1+(0,0,k))+(0,0,-k)) = q.2
      rw [hc,hu]
      exact hq
    refine ⟨quotientOrientedFace _ r,⟨r,hr,rfl⟩,?_⟩
    exact (physicalInterfacePlaquetteEquiv_translate U hn M hM q.1.1 (0,0,k) q.1.2).symm

/-- The admissible contact energy of an actual interface is unchanged by vertical shift. -/
theorem physicalInterfaceContactEnergy_vertical {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (β : ℝ) {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
    (M : TorusTiling n Θ₁ Θ₂) (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
    (I : UnboundedBubbleFreeInterface n Θ₁ Θ₂) (k : ℤ) :
    (interfaceContactFunctional U.family β (interfacePhysicalContactWorld U hn M)).U
      (interfacePhysicalContactFaces U hn M hM (physicalInterfaceVerticalAction k I).periodicSurface) =
    (interfaceContactFunctional U.family β (interfacePhysicalContactWorld U hn M)).U
      (interfacePhysicalContactFaces U hn M hM I.periodicSurface) := by
  rw [physicalInterfaceContactFaces_vertical, interfaceContactEnergy_translate]

/-- The actual area-plus-contact Boltzmann weight is vertically invariant. -/
theorem physicalInterfacePerturbedWeight_vertical {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (β : ℝ) {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
    (M : TorusTiling n Θ₁ Θ₂) (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
    (I : UnboundedBubbleFreeInterface n Θ₁ Θ₂) (k : ℤ) :
    interfacePerturbedWeight U β hn M hM (physicalInterfaceVerticalAction k I) =
      interfacePerturbedWeight U β hn M hM I := by
  unfold interfacePerturbedWeight
  rw [physicalInterfaceContactEnergy_vertical]
  simp only [physicalInterfaceVerticalAction_val, physicalInterface_area_vertical]

/-- Exact perturbed band/root partition identity, before normalization.
This is the weight-transport part of the proof of Proposition 6.19 [`prop:physical-interface-law`]. -/
theorem physicalInterface_band_perturbed_sum {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (β : ℝ) {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ)) (M : ℕ)
    (φ : TorusTiling n Θ₁ Θ₂) (hφ : φ ∈ gammaCompatible n Θ₁ Θ₂) :
    (∑' J : BubbleFreeInterfaceConfig n Θ₁ Θ₂ M,
      interfacePerturbedWeight U β hn φ hφ (physicalInterfaceBandInclusion J)) =
      ∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂,
        (interfaceBandTranslateCount n Θ₁ Θ₂ I.1.1 M : ENNReal) *
          interfacePerturbedWeight U β hn φ hφ I.1 := by
  rw [← physicalInterface_band_sum]
  apply tsum_congr
  intro J
  exact (physicalInterfacePerturbedWeight_vertical U β hn φ hφ
    (physicalInterfaceBandInclusion J) _).symm

end
end TiltedIsing.Impl.Transfer

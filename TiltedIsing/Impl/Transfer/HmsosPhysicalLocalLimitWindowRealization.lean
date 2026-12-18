-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitSubwindowSelection
public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitWindowAnchors
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitAtomPatchAgreement
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitMatchingAction

/-! # HMSOS window realization in the normalized limiting reference

See the proof of Theorem 6.17 [`thm:hmsos-physical-local-limit`]. All subwindows of a fixed window are matched to the
same periodic atom, and the entire family uses one common height shift.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open Filter Topology
open TiltedIsing.Impl.Hmsos TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

private theorem finite_raw_orientation (M : PlaneHoneycombMatching) (V : Finset HexVertex) :
    ∃ E : Finset (HexVertex × HexVertex), ∀ N : PlaneHoneycombMatching,
      (∀ e ∈ E, hmsosRawMatchingObservation N e = hmsosRawMatchingObservation M e) →
      ∀ v ∈ V, N.val v = M.val v := by
  let edge (v : HexVertex) :=
    if v.2 = true then (v, M.mate v) else (M.mate v, v)
  refine ⟨V.image edge, ?_⟩
  intro N hN v hv
  have he := hN (edge v) (Finset.mem_image_of_mem _ hv)
  have hcolor : (M.mate v).2 = !v.2 := by
    rcases v with ⟨z,b⟩
    cases b <;> rfl
  have hm : (edge v).1.2 = true ∧ (edge v).2 = M.mate (edge v).1 := by
    by_cases hb : v.2 = true
    · simp [edge, hb]
    · have hw : v.2 = false := Bool.eq_false_of_not_eq_true hb
      simp [edge, hb, hcolor, PeriodicHoneycombMatching.involutive M v]
  have ht : hmsosRawMatchingObservation M (edge v) = true :=
    decide_eq_true ((hmsosMatchingSurface_edge_iff _ _).mpr hm)
  have hn : (edge v).1.2 = true ∧ (edge v).2 = N.mate (edge v).1 :=
    (hmsosMatchingSurface_edge_iff _ _).mp (of_decide_eq_true (he.trans ht))
  have hmate : M.mate v = N.mate v := by
    by_cases hb : v.2 = true
    · simpa [edge, hb] using hn.2
    · have h := congrArg N.mate hn.2
      simpa [edge, hb, PeriodicHoneycombMatching.involutive N (M.mate v)] using h.symm
  exact (planeMatching_orientation_eq_of_mate_eq M N hmate).symm

private def orbitMatching {n Θ₁ Θ₂ : ℕ+} (q : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂) :
    PlaneHoneycombMatching :=
  hmsosMatchingForgetPeriods (rootingT1PeriodicMatching n Θ₁ Θ₂ q.out.val
    (physicalHmsosRootingClass_eq_periods n Θ₁ Θ₂ ▸ q.out.property))

private theorem orbit_matching_shift {n Θ₁ Θ₂ : ℕ+}
    (q : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂) :
    ∃ k : ℤ, ∀ c, hmsosPalmSortedReferenceSpin (orbitMatching q) c =
      (hmsosOrbitReference q).sortSpin (c + (k,k,k)) := by
  let k := diagonalSurfaceHeight (rootingT1Config q.out.val) 0
  refine ⟨k, fun c => ?_⟩
  change matchingSurface (orbitMatching q) (footprintSortCube c + (1,1,1)) =
    rootingT1Config q.out.val (footprintSortCube (c + (k,k,k)))
  have h := rootingT1Config_eq_diagonalTranslate_matchingSurface n Θ₁ Θ₂ q.out.val
    (physicalHmsosRootingClass_eq_periods n Θ₁ Θ₂ ▸ q.out.property)
  change rootingT1Config q.out.val = physicalHmsosCubeTranslate (k-1,k-1,k-1)
    (matchingSurface (orbitMatching q)) at h
  rw [h]
  change matchingSurface (orbitMatching q) (footprintSortCube c + (1,1,1)) =
    matchingSurface (orbitMatching q) (footprintSortCube (c + (k,k,k)) - (k-1,k-1,k-1))
  congr 1
  ext <;> simp [footprintSortCube, Prod.sub_def] <;> omega

private theorem orbit_matching_ends {n Θ₁ Θ₂ : ℕ+}
    (q : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂) :
    ∀ i : Fin 3, HasFiberEnds i (matchingSurface (orbitMatching q)) := by
  let k := diagonalSurfaceHeight (rootingT1Config q.out.val) 0
  have h := rootingT1Config_eq_diagonalTranslate_matchingSurface n Θ₁ Θ₂ q.out.val
    (physicalHmsosRootingClass_eq_periods n Θ₁ Θ₂ ▸ q.out.property)
  change rootingT1Config q.out.val = physicalHmsosCubeTranslate (k-1,k-1,k-1)
    (matchingSurface (orbitMatching q)) at h
  have he : matchingSurface (orbitMatching q) = diagonalShiftSpin (k-1) (rootingT1Config q.out.val) := by
    funext c
    exact (by simpa [diagonalShiftSpin, physicalHmsosCubeTranslate] using
      (congrFun h (c + (k-1,k-1,k-1))).symm)
  rw [he]
  exact fun i => diagonalShiftSpin_fiberEnds (k-1) i _ ((hmsosOrbitReference q).ends i)

private theorem orbit_matching_raw {n Θ₁ Θ₂ : ℕ+}
    (q : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂) (e : HexVertex × HexVertex)
    (D : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ → HmsosCommonDecoration) :
    (physicalPalmDiagonalObservation D q).1 e = hmsosRawMatchingObservation (orbitMatching q) e := by
  change decide (e ∈ surfacePlaquetteImage (rootingT1Config q.out.val)) =
    decide (e ∈ surfacePlaquetteImage (matchingSurface (orbitMatching q)))
  rw [orbitMatching, hmsosMatchingForgetPeriods_surface, rootingT1PeriodicMatching_surfaceImage]

/-- Cylinder support suffices for simultaneous window realization over
the canonical normalized matching with ended fibers. -/
theorem hmsosPlanarWindowsRealizable_of_cylinderSupport
    (n Θ₁ Θ₂ : ℕ → ℕ+)
    (observe : ∀ n Θ₁ Θ₂ : ℕ+, PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ → HmsosCommonDecoration)
    (ho : HmsosCommonObservationSystemFaithful observe)
    (ω : HmsosCommonDiagonalData) (M : PlaneHoneycombMatching)
    (hM : ∀ i : Fin 3, HasFiberEnds i (matchingSurface M))
    (href : ω.1 = hmsosRawMatchingObservation M)
    (hplanar : ∀ B, ∃ L, ω.2 B = .inl L)
    (hcyl : HmsosCylinderApproximable n Θ₁ Θ₂ observe ω) :
    HmsosPlanarWindowsRealizable (hmsosPalmPlanarReference M hM) ω.2 := by
  intro A
  obtain ⟨L,hL⟩ := hplanar A
  obtain ⟨F,rfl⟩ := Quotient.exists_rep L
  obtain ⟨V,hV⟩ := hmsosWindowAnchors_transfer M hM F
  obtain ⟨E,hE⟩ := finite_raw_orientation M V
  obtain ⟨j,_,q,hq⟩ := hcyl E A.powerset 0
  let N := orbitMatching q
  have hN := orbit_matching_ends q
  have hr : ∀ v ∈ V, N.val v = M.val v := by
    apply hE
    intro e he
    have heq := congrFun (congrArg Prod.fst hq) ⟨e,he⟩
    change (physicalPalmDiagonalObservation (observe (n j) (Θ₁ j) (Θ₂ j)) q).1 e =
      ω.1 e at heq
    rwa [orbit_matching_raw, href] at heq
  have hw (B : Finset HexVertex) (hB : B ⊆ A) :
      observe (n j) (Θ₁ j) (Θ₂ j) q B = ω.2 B :=
    congrFun (congrArg Prod.snd hq) ⟨B,Finset.mem_powerset.mpr hB⟩
  let ψ := hmsosOrbitReference q
  let σ := hmsosOrbitFiberState q
  have hmono : HMSOSLocalMonotonicity σ.val :=
    (physicalHmsosReferenceFiber_toQuotient ψ ⟨q.out,rfl⟩).property
  obtain ⟨τ,hτ,hpresent⟩ := hmsosEmbeddedPeriodicList_realizes_subwindows ψ σ hmono A ω.2
    (fun B hB => hw B hB ▸ ho (n j) (Θ₁ j) (Θ₂ j) q B) (fun B _ => hplanar B)
  obtain ⟨t,ht⟩ := orbit_matching_shift q
  let φ := hmsosPalmPlanarReference N hN
  have ht' : ∀ c, φ.spin c = (hmsosPeriodicPlanarReference ψ).spin (c + (t,t,t)) := ht
  let T := hmsosPlanarConfigurationShift (hmsosPeriodicPlanarReference ψ) φ t ht' τ
  have hobs (B : Finset HexVertex) (hB : B ⊆ A) :
      ω.2 B = hmsosCommonPlanarObservation φ T B :=
    (hτ B hB).trans (hmsosPlanarConfigurationShift_observation (hmsosPeriodicPlanarReference ψ) φ t ht' τ B).symm
  have hp : T.present = (hmsosPlanarDefectList φ T A : Set HmsosPlanarDefectMark) := by
    have hlist := hmsosPlanarConfigurationShift_list
      (hmsosPeriodicPlanarReference ψ) φ t ht' τ A
    change hmsosPlanarDefectList φ T A = _ at hlist
    rw [hlist]
    change hmsosPlanarMarkShift t '' τ.present =
      (hmsosPlanarListShift t (hmsosPlanarDefectList _ τ A) : Set HmsosPlanarDefectMark)
    rw [hpresent]
    exact (Finset.coe_image ..).symm
  have hlist := Sum.inl.inj (hL.symm.trans (hobs A (Finset.Subset.refl A)))
  obtain ⟨k,hk⟩ := Quotient.exact hlist
  have he : T.present = (hmsosPlanarListShift k F : Set HmsosPlanarDefectMark) := by
    rw [hp, ← hk]
  obtain ⟨U, _, hU⟩ := hV N hN hr T k he
  exact ⟨U, fun B hB => (hobs B hB).trans (hU B).symm⟩

private theorem rawMatching_of_cylinderSupport
    (n Θ₁ Θ₂ : ℕ → ℕ+)
    (observe : ∀ n Θ₁ Θ₂ : ℕ+, PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ → HmsosCommonDecoration)
    (ω : HmsosCommonDiagonalData) (hcyl : HmsosCylinderApproximable n Θ₁ Θ₂ observe ω) :
    ∃ M : PlaneHoneycombMatching, hmsosRawMatchingObservation M = ω.1 := by
  let : Encodable (HexVertex × HexVertex) := Encodable.ofCountable _
  let E (j : ℕ) := (Finset.range j).image
    (fun i => (Encodable.decode (α := HexVertex × HexVertex) i).getD default)
  choose k hk q hq using fun j => hcyl (E j) ∅ 0
  have hlim : Tendsto (fun j => hmsosRawMatchingObservation (orbitMatching (q j)))
      atTop (𝓝 ω.1) := by
    apply tendsto_pi_nhds.mpr
    intro e
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (Encodable.encode e)] with j hj
    have he : e ∈ E j := Finset.mem_image.mpr
      ⟨Encodable.encode e, Finset.mem_range.mpr hj, by rw [Encodable.encodek]; rfl⟩
    have h := congrFun (congrArg Prod.fst (hq j)) ⟨e,he⟩
    change (physicalPalmDiagonalObservation (observe (n (k j)) (Θ₁ (k j)) (Θ₂ (k j)))
      (q j)).1 e = ω.1 e at h
    rw [orbit_matching_raw] at h
    exact h.symm
  exact hmsosRawMatchingObservation_isClosedEmbedding.isClosed_range.mem_of_tendsto hlim
    (Filter.Eventually.of_forall fun j => ⟨orbitMatching (q j), rfl⟩)

private theorem normalized_sorted_diagonal_ends (M : PlaneHoneycombMatching) :
    ∀ p, HasEnds (diagonalSurfaceFiber (hmsosPalmSortedReferenceSpin M) p) := by
  intro p
  let x := diagProj (footprintSortCube (matchingCube p 0))
  have value (k : ℤ) : diagonalSurfaceFiber (hmsosPalmSortedReferenceSpin M) p k =
      decide (k + 1 + p.2 ≤ matchingHeight M x) := by
    unfold diagonalSurfaceFiber hmsosPalmSortedReferenceSpin matchingSurface
    have he : diagProj (footprintSortCube (matchingCube p k) + (1,1,1)) = x := by
      ext <;> simp [x, diagProj, footprintSortCube, matchingCube]
    rw [he]
    congr 1
    simp [footprintSortCube, matchingCube]
    omega
  refine ⟨⟨matchingHeight M x - p.2, fun k hk => ?_⟩,
    ⟨matchingHeight M x - p.2, fun k hk => ?_⟩⟩
  · rw [value]
    exact decide_eq_true (by omega)
  · rw [value]
    exact decide_eq_false (by omega)

private theorem sorting_matching_tiling
    (ω : HmsosCommonDiagonalData) (φ : PlanarFootprintReference)
    (hφ : ω.1 = (fun e => decide ((hmsosUnsortHex e.1,hmsosUnsortHex e.2) ∈ φ.tiling)))
    (M : PlaneHoneycombMatching) (hM : hmsosRawMatchingObservation M = ω.1) :
    φ.tiling = surfacePlaquetteImage (hmsosPalmSortedReferenceSpin M) := by
  ext e
  have inverse (v : HexVertex) : hmsosUnsortHex (hmsosSortHex v) = v := by
    obtain ⟨z,b⟩ := v
    cases b <;> ext <;> simp [hmsosUnsortHex, hmsosSortHex] <;> omega
  have he := congrFun (hM.trans hφ) (hmsosSortHex e.1,hmsosSortHex e.2)
  simp only [inverse] at he
  change decide ((hmsosSortHex e.1,hmsosSortHex e.2) ∈
    surfacePlaquetteImage (matchingSurface M)) = decide (e ∈ φ.tiling) at he
  have ht := hmsosSortedSurface_membership (fun c => matchingSurface M (c + (1,1,1))) e
  rw [show hmsosPalmSortedReferenceSpin M =
    (fun c => matchingSurface M (footprintSortCube c + (1,1,1))) from rfl, ht]
  rw [show (fun c => matchingSurface M (c + (1,1,1))) =
    sosLocalitySpinShift (1,1,1) (matchingSurface M) from rfl, sosLocalitySpinShift_surfaceImage_diagonal]
  exact (decide_eq_decide.mp he).symm

/-- Every compatible cylinder system in the planar branch realizes its
windows over its proper limiting reference (the proof of Theorem 6.17 [`thm:hmsos-physical-local-limit`]). -/
theorem hmsosJointWindowRealization_node : HmsosJointWindowRealization := by
  intro n Θ₁ Θ₂ θ₁ θ₂ hθ₁ hθ₂ hw observe ho ω φ hφ hplanar hcyl
  obtain ⟨M,hM⟩ := rawMatching_of_cylinderSupport n Θ₁ Θ₂ observe ω hcyl
  let spin := hmsosPalmSortedReferenceSpin M
  have htiling := sorting_matching_tiling ω φ hφ M hM
  obtain ⟨t,ht⟩ := hmsosMonotoneSpin_commonLiftShift φ.spin spin φ.monotone
    (hmsosPalmSortedReferenceSpin_monotone M) (hmsosPlanarReference_diagonalEnds φ)
    (normalized_sorted_diagonal_ends M) htiling
  have hendsSorted : ∀ i : Fin 3, HasFiberEnds i spin := by
    rw [show spin = diagonalShiftSpin t φ.spin from funext ht]
    exact fun i => diagonalShiftSpin_fiberEnds t i _ (φ.ends i)
  have hends : ∀ i : Fin 3, HasFiberEnds i (matchingSurface M) := by
    let τ : Cube → Bool := fun c => spin (c.2.1-1,c.2.2-1,c.1-1)
    have he : matchingSurface M = τ := by
      funext c
      unfold τ spin hmsosPalmSortedReferenceSpin
      congr 1
      ext <;> simp [footprintSortCube]
    rw [he]
    intro i c
    let d : Cube := (c.2.1-1,c.2.2-1,c.1-1)
    let j : Fin 3 := ⟨(i.val+2)%3,Nat.mod_lt _ (by norm_num)⟩
    obtain ⟨⟨L,hL⟩,⟨R,hR⟩⟩ := hendsSorted j d
    have hf (k : ℤ) : fiber i τ c k = fiber j spin d (k-1) := by
      fin_cases i <;> rfl
    refine ⟨⟨L+1,fun k hk => ?_⟩,⟨R+1, fun k hk => ?_⟩⟩
    · rw [hf]
      exact hL _ (by omega)
    · rw [hf]
      exact hR _ (by omega)
  have h := hmsosPlanarWindowsRealizable_of_cylinderSupport n Θ₁ Θ₂ observe ho ω M hends
    hM.symm hplanar hcyl
  intro A
  obtain ⟨σ,hσ⟩ := h A
  let ψ := hmsosPalmPlanarReference M hends
  have hs (c : Cube) : φ.spin c = ψ.spin (c + (-t,-t,-t)) := by
    have hu := ht (c + (-t,-t,-t))
    change spin (c + (-t,-t,-t)) = φ.spin (c + (-t,-t,-t) + (t,t,t)) at hu
    have hc : c + (-t,-t,-t) + (t,t,t) = c := by ext <;> simp
    rw [hc] at hu
    exact hu.symm
  refine ⟨hmsosPlanarConfigurationShift ψ φ (-t) hs σ, fun B hB => ?_⟩
  exact (hσ B hB).trans (hmsosPlanarConfigurationShift_observation ψ φ (-t) hs σ B).symm

end
end TiltedIsing.Impl.Transfer
end

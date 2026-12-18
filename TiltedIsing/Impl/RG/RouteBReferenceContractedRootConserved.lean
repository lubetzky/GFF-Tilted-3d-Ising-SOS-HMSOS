-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceAllocatedPreparedLoop
public import TiltedIsing.Impl.RG.RouteBReferenceContractedRootDatum
public import TiltedIsing.Impl.RG.RouteBReferenceBranchReciprocal
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumCorrectionAllocatedLimit
import TiltedIsing.Impl.RG.RouteBReferenceAllocatedFieldFourier
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusRepeatedRoots

/-! # The contracted ordered-field roots at conserved transfer -/

public section

open scoped BigOperators
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Classical Packet3 PlaneContract

/-- The signed conserved Fourier row for one ordered owner and exterior order. -/
@[expose] noncomputable def routeBConservedOwnerRead
    (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ) (j : ℕ) (B : SelectedPlaneWords)
    {r m : ℕ} (d : JetKernelOneStepColorDatum (r+1))
    (α : Fin d.external → Fin 4) (u : Fin d.external → ℝ × ℝ)
    (η : Fin m → ℝ × ℝ) (col : Fin m → Fin 3)
    (owner : Fin m → Fin (r+1)) (π : Equiv.Perm (Fin d.external)) : ℂ :=
  let C := (((r+1).factorial : ℂ)⁻¹ * (m.factorial : ℂ)⁻¹) *
    (∏ v, (((item5AllocationSlots owner v).length).factorial : ℂ)) *
    (((d.external.factorial : ℂ)⁻¹ * (π.sign : ℂ)) *
      (jetKernelOneStepDatumNormalization d.family * d.family.wickSign))
  C * ∑ σ : Equiv.Perm (Fin d.pairs),
    if hc : (diracWickContractionGraph d.family.blackVertex d.family.whiteVertex σ).reachableSetoid = ⊤ then
      ∑ ω : Fin d.pairs → Fin 2,
        routeBAllocatedPreparedLoop D z j B d owner σ ω hc (α ∘ π) (u ∘ π) η col
    else 0

/-- The conserved Fourier value of one contracted lattice datum, resolved
by ordered source owners, exterior permutations, matchings and line flavours. -/
@[expose] noncomputable def routeBConservedAllocatedRead
    (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ) (j : ℕ) (B : SelectedPlaneWords)
    {r m : ℕ} (d : JetKernelOneStepColorDatum (r+1))
    (α : Fin d.external → Fin 4) (u : Fin d.external → ℝ × ℝ)
    (η : Fin m → ℝ × ℝ) (col : Fin m → Fin 3) : ℂ :=
  ∑ owner : Fin m → Fin (r+1), ∑ π : Equiv.Perm (Fin d.external),
    routeBConservedOwnerRead D z j B d α u η col owner π

/-- The self root reads the signed allocated Fourier sum at conserved transfer. -/
theorem packet9RouteB_selfFieldFourier_hasSum_conserved
    (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ) (j M : ℕ) (band : ℝ) (hz : ‖z j‖ < 1)
    {U : SourceWord → Raw} (B : SelectedPlaneWords) (hU : PhysicalT2SourceCovariant D.shell.p U)
    {m : ℕ} (d : JetKernelOneStepCanonicalSelfIndex)
    (α : Fin d.datum.external → Fin 4) (u : Fin d.datum.external → ℝ × ℝ) (η : Fin m → ℝ × ℝ) (col : Fin m → Fin 3)
    (hm : m ≤ M) (hu : ∀ l, momentumNorm (D.A (u l)) < 2 * infraredScale D.shell (j+1))
    (hη : ∀ l, ‖η l‖ ≤ band)
    (hRaw : ∀ e n (a : Fin n → JetLeg) x, (∑ l, referenceFlavorCharge (a l).1) ≠ 0 → U e n a x = 0)
    (hIncoming : Packet9RouteBPreparedIncomingOnBand D j band M U B)
    {κ ρ Ci Cg Cp x K : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (hCi : 0 ≤ Ci) (hCg : 0 < Cg) (hGram : 4*(Real.sqrt Cg / ρ) ≤ 1/4)
    (hSmall : 2*(Ci/Cg)*x < 1) (hK : 1 ≤ K)
    (hSectors : ∀ {n : ℕ} (c : Fin n → Fin 3),
      Summable (correctionSectorRow U c κ ρ (infraredScale D.shell j)))
    (hOrd : (∑' v, correctionSectorRow U (Fin.elim0 : Fin 0 → Fin 3) κ ρ
      (infraredScale D.shell j) v) < x)
    (hBox : ∀ i l, |jetMomentumCoordinate (u i) l| ≤ K * infraredScale D.shell j) :
    let G := sourceRGShellPairing D (criticalComplexShells D z true j)
    let I := (Fin d.datum.external → JetMultiIndex) × RGAnchoredPositionTuple (d.datum.external+m-1)
    let Y (v : I) := v.2.val ∘ (nativeUVC3LatticeSlots d.datum.external m d.datum.nonconstant).symm
    let e (v : I) := List.ofFn (fun l => (selectedPatchFourierCoord (Y v (.inr l)),col l))
    let a (v : I) (i : Fin d.datum.external) := (α i,v.1 i)
    let test (v : I) := (jetSymbolPhase α u (Y v ∘ Sum.inl) * jetWordMultiplier α v.1 u) *
      ∏ l, o4WardSamplingPhase (η l) (rgIntegerDisplacement (Y v (.inr l)))
    let total := (∑ l, infraredPhysicalMomenta D.shell.p α u l) + ∑ l, η l
    SourceMergerRowBounds (sourceRGRescaledPairing G (infraredScale D.shell j)) κ
      (infraredScale D.shell j) Ci Cg Cp →
    (∀ a b : JetLeg, Summable (fun x : Pt => ‖G.value (a,x) (b,0)‖)) →
    total = 0 →
    HasSum (fun v => orderedFieldRoot G U (e v) (.inr (.inl d)) d.datum.external (a v) (Y v ∘ Sum.inl) * test v)
      (routeBConservedAllocatedRead D z j B d.datum α u η col) := by
  intro G I Y e a test total hBounds hLine hTotal
  let root : OrderedFieldRoot := .inr (.inl d)
  let raw (v : Σ i : I, RouteBAllocatedFieldHistory d.datum (e i)) :=
    routeBAllocatedFieldHistoryRow G d.datum U (e v.1) (a v.1) (Y v.1 ∘ Sum.inl) v.2 * test v.1
  have hMass := (packet9RouteB_fourierEnvelopeMass_of_finiteSectors
    hBounds hκ hCi hCg hρ hGram hSmall hK U hU.norm_translate hSectors hOrd d.datum.nonconstant col α u η
    hBox).prod_symm.prod_factor root
  have hEach (v : I) := packet9RouteB_allocatedFieldHistories_of_relativeSectors
    hBounds hρ U hU.norm_translate hSectors d.datum (e v) (a v) (Y v ∘ Sum.inl)
  have hAbs : Summable (fun v => ‖raw v‖) := by
    apply (summable_sigma_of_nonneg (fun v => norm_nonneg (raw v))).2
    refine ⟨fun i => ?_, ?_⟩
    · simpa only [raw, norm_mul] using (hEach i).1.mul_right ‖test i‖
    · refine hMass.congr fun i => ?_
      change vacuumPlanarAllocatedCorrectionEnvelope G d.datum U (e i) d.datum.external (a i)
        (Y i ∘ Sum.inl) * ‖test i‖ = ∑' t, ‖raw ⟨i,t⟩‖
      simp only [raw, norm_mul, tsum_mul_right, (hEach i).2.2]
  have hRead : (∑' v, raw v) = routeBConservedAllocatedRead D z j B d.datum α u η col :=
    packet9RouteB_allocatedFieldFourier_eq_preparedLoops_of_conserved D z j M band hz
      B hU d.datum α u η col hm hu hη hRaw hIncoming hκ hρ hSectors hLine hAbs hTotal
  have hSum := hAbs.of_norm.hasSum.sigma fun i =>
    (hEach i).2.1.mul_right (test i)
  rw [hRead] at hSum
  refine hSum.congr_fun fun v => ?_
  rw [vacuumPlanar_orderedFieldRoot_unary_eq_allocated]

/-- The branching root reads the signed allocated Fourier sum at conserved transfer. -/
theorem packet9RouteB_branchingFieldFourier_hasSum_conserved
    (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ) (j M : ℕ) (band : ℝ) (hz : ‖z j‖ < 1)
    {U : SourceWord → Raw} (B : SelectedPlaneWords) (hU : PhysicalT2SourceCovariant D.shell.p U)
    {r m : ℕ} (d : JetKernelOneStepColorDatum (r+2))
    (α : Fin d.external → Fin 4) (u : Fin d.external → ℝ × ℝ) (η : Fin m → ℝ × ℝ) (col : Fin m → Fin 3)
    (hm : m ≤ M) (hu : ∀ l, momentumNorm (D.A (u l)) < 2 * infraredScale D.shell (j+1))
    (hη : ∀ l, ‖η l‖ ≤ band)
    (hRaw : ∀ e n (a : Fin n → JetLeg) x, (∑ l, referenceFlavorCharge (a l).1) ≠ 0 → U e n a x = 0)
    (hIncoming : Packet9RouteBPreparedIncomingOnBand D j band M U B)
    {κ ρ Ci Cg Cp x K : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (hCi : 0 ≤ Ci) (hCg : 0 < Cg) (hGram : 4*(Real.sqrt Cg / ρ) ≤ 1/4)
    (hSmall : 2*(Ci/Cg)*x < 1) (hK : 1 ≤ K)
    (hSectors : ∀ {n : ℕ} (c : Fin n → Fin 3),
      Summable (correctionSectorRow U c κ ρ (infraredScale D.shell j)))
    (hOrd : (∑' v, correctionSectorRow U (Fin.elim0 : Fin 0 → Fin 3) κ ρ
      (infraredScale D.shell j) v) < x)
    (hBox : ∀ i l, |jetMomentumCoordinate (u i) l| ≤ K * infraredScale D.shell j) :
    let G := sourceRGShellPairing D (criticalComplexShells D z true j)
    let I := (Fin d.external → JetMultiIndex) × RGAnchoredPositionTuple (d.external+m-1)
    let Y (v : I) := v.2.val ∘ (nativeUVC3LatticeSlots d.external m d.nonconstant).symm
    let e (v : I) := List.ofFn (fun l => (selectedPatchFourierCoord (Y v (.inr l)),col l))
    let a (v : I) (i : Fin d.external) := (α i,v.1 i)
    let test (v : I) := (jetSymbolPhase α u (Y v ∘ Sum.inl) * jetWordMultiplier α v.1 u) *
      ∏ l, o4WardSamplingPhase (η l) (rgIntegerDisplacement (Y v (.inr l)))
    let total := (∑ l, infraredPhysicalMomenta D.shell.p α u l) + ∑ l, η l
    SourceMergerRowBounds (sourceRGRescaledPairing G (infraredScale D.shell j)) κ
      (infraredScale D.shell j) Ci Cg Cp →
    (∀ a b : JetLeg, Summable (fun x : Pt => ‖G.value (a,x) (b,0)‖)) →
    total = 0 →
    HasSum (fun v => orderedFieldRoot G U (e v) (.inr (.inr ⟨r,d⟩)) d.external (a v) (Y v ∘ Sum.inl) * test v)
      (routeBConservedAllocatedRead D z j B d α u η col) := by
  intro G I Y e a test total hBounds hLine hTotal
  have hSeries := packet9RouteB_allocatedFieldFourier_of_finiteSectors hBounds hκ hCi hCg hρ
    hGram hSmall hK U hU.norm_translate hSectors hOrd d col α u η hBox
  let raw (v : Σ i : I, RouteBAllocatedFieldHistory d (e i)) :=
    routeBAllocatedFieldHistoryRow G d U (e v.1) (a v.1) (Y v.1 ∘ Sum.inl) v.2 * test v.1
  have hRead : (∑' v, raw v) = routeBConservedAllocatedRead D z j B d α u η col :=
    packet9RouteB_allocatedFieldFourier_eq_preparedLoops_of_conserved D z j M band hz
      B hU d α u η col hm hu hη hRaw hIncoming hκ hρ hSectors hLine hSeries.1 hTotal
  have hSum : HasSum (fun v => orderedFieldRoot G U (e v) (.inr (.inr ⟨r,d⟩))
      d.external (a v) (Y v ∘ Sum.inl) * test v) (∑' v, raw v) := hSeries.2
  exact hRead ▸ hSum

/-- The signed noncarry part of the actual ordered-field root series,
grouped by its arity and incoming degree vector at conserved transfer. -/
theorem packet9RouteB_contractedRootFourier_eq_degreeSum
    (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ) (j M : ℕ) (band : ℝ) (hz : ‖z j‖ < 1)
    {U : SourceWord → Raw} (B : SelectedPlaneWords) (hU : PhysicalT2SourceCovariant D.shell.p U)
    {f m : ℕ} (hf : 2 ≤ f)
    (α : Fin f → Fin 4) (u : Fin f → ℝ × ℝ) (η : Fin m → ℝ × ℝ) (col : Fin m → Fin 3)
    (hm : m ≤ M) (hu : ∀ l, momentumNorm (D.A (u l)) < 2 * infraredScale D.shell (j+1))
    (hη : ∀ l, ‖η l‖ ≤ band)
    (hRaw : ∀ e n (a : Fin n → JetLeg) x, (∑ l, referenceFlavorCharge (a l).1) ≠ 0 → U e n a x = 0)
    (hIncoming : Packet9RouteBPreparedIncomingOnBand D j band M U B)
    {κ ρ Ci Cg Cp x K : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (hCi : 0 ≤ Ci) (hCg : 0 < Cg) (hGram : 4*(Real.sqrt Cg / ρ) ≤ 1/4)
    (hSmall : 2*(Ci/Cg)*x < 1) (hK : 1 ≤ K)
    (hSectors : ∀ {n : ℕ} (c : Fin n → Fin 3),
      Summable (correctionSectorRow U c κ ρ (infraredScale D.shell j)))
    (hOrd : (∑' v, correctionSectorRow U (Fin.elim0 : Fin 0 → Fin 3) κ ρ
      (infraredScale D.shell j) v) < x)
    (hBox : ∀ i l, |jetMomentumCoordinate (u i) l| ≤ K * infraredScale D.shell j) :
    let G := sourceRGShellPairing D (criticalComplexShells D z true j)
    let I := (Fin f → JetMultiIndex) × RGAnchoredPositionTuple (f+m-1)
    let Y (v : I) := v.2.val ∘ (nativeUVC3LatticeSlots f m hf).symm
    let e (v : I) := List.ofFn (fun l => (selectedPatchFourierCoord (Y v (.inr l)),col l))
    let a (v : I) (i : Fin f) := (α i,v.1 i)
    let test (v : I) := (jetSymbolPhase α u (Y v ∘ Sum.inl) * jetWordMultiplier α v.1 u) *
      ∏ l, o4WardSamplingPhase (η l) (rgIntegerDisplacement (Y v (.inr l)))
    let total := (∑ l, infraredPhysicalMomenta D.shell.p α u l) + ∑ l, η l
    SourceMergerRowBounds (sourceRGRescaledPairing G (infraredScale D.shell j)) κ
      (infraredScale D.shell j) Ci Cg Cp →
    (∀ a b : JetLeg, Summable (fun x : Pt => ‖G.value (a,x) (b,0)‖)) →
    total = 0 →
    Summable (fun v : I × OrderedFieldRoot =>
      ‖orderedFieldRoot G U (e v.1) v.2 f (a v.1) (Y v.1 ∘ Sum.inl) * test v.1‖) ∧
    (∑' root : RouteBContractedRoot, ∑' v : I,
      orderedFieldRoot G U (e v) (.inr root) f (a v) (Y v ∘ Sum.inl) * test v) =
      ∑' k : RouteBContractedDegreeKey, ∑' b : RouteBFixedDegreeDatum k.2.val f,
        routeBConservedAllocatedRead D z j B b.val
          (α ∘ finCongr b.property.2.1) (u ∘ finCongr b.property.2.1) η col := by
  intro G I Y e a test total hBounds hLine hTotal
  let raw (v : I × OrderedFieldRoot) :=
    orderedFieldRoot G U (e v.1) v.2 f (a v.1) (Y v.1 ∘ Sum.inl) * test v.1
  let E := routeBContractedRootDatumEquiv
  let data (b : Σ r : ℕ, {L : JetKernelOneStepColorDatum (r+1) // r = 0 → 0 < L.pairs}) :=
    if h : b.2.val.external = f then
      routeBConservedAllocatedRead D z j B b.2.val (α ∘ finCongr h) (u ∘ finCongr h) η col
    else 0
  have hEnv := packet9RouteB_fourierEnvelopeMass_of_finiteSectors hBounds hκ hCi hCg hρ hGram hSmall hK
    U hU.norm_translate hSectors hOrd hf col α u η hBox
  have hMass : Summable (fun v => ‖raw v‖) := by
    refine hEnv.of_nonneg_of_le (fun _ => norm_nonneg _) fun v => ?_
    change ‖orderedFieldRoot G U (e v.1) v.2 f (a v.1) (Y v.1 ∘ Sum.inl) * test v.1‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right
      ((allWord_orderedFieldRoot_limit_of_relativeSectors (l := pure ()) hBounds hρ
        (fun _ : Unit => U) U U hU.norm_translate hSectors (fun _ _ _ _ _ => le_rfl)
        (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => tendsto_const_nhds) _ _ _ _ v.2).1 ())
      (norm_nonneg _)
  refine ⟨hMass, ?_⟩
  have hEach (root : RouteBContractedRoot) :
      (∑' v : I, raw (v, .inr root)) = data (E root) := by
    rcases root with b | ⟨r,b⟩
    · change _ = data (routeBContractedRootDatumEquiv (.inl b))
      rw [routeBContractedRootDatumEquiv_self]
      by_cases hd : b.datum.external = f
      · subst f
        unfold data
        rw [dite_eq_left rfl]
        exact (packet9RouteB_selfFieldFourier_hasSum_conserved D z j M band hz B hU
          b α u η col hm hu hη hRaw hIncoming hκ hρ hCi hCg hGram hSmall hK hSectors hOrd hBox
          hBounds hLine hTotal).tsum_eq
      · unfold data
        rw [dite_eq_right hd]
        refine (tsum_congr fun v => ?_).trans (tsum_zero : (∑' v : I, (0 : ℂ)) = 0)
        change orderedFieldRoot G U (e v) (.inr (.inl b)) f (a v) (Y v ∘ Sum.inl) * test v = 0
        rw [vacuumPlanar_orderedFieldRoot_unary_eq_allocated]
        have hZero (F : Fin 1 → Raw) :
            sourceRGRawColorContraction G 1 b.datum F f (a v) (Y v ∘ Sum.inl) = 0 := by
          unfold sourceRGRawColorContraction sourceRGRawSector
          split
          · rename_i h
            exact (hd h.symm).elim
          · rfl
        simp [allocate, hZero]
    · change _ = data (routeBContractedRootDatumEquiv (.inr ⟨r,b⟩))
      rw [routeBContractedRootDatumEquiv_branch]
      by_cases hd : b.external = f
      · subst f
        unfold data
        rw [dite_eq_left rfl]
        exact (packet9RouteB_branchingFieldFourier_hasSum_conserved D z j M band hz B hU
          b α u η col hm hu hη hRaw hIncoming hκ hρ hCi hCg hGram hSmall hK hSectors hOrd hBox
          hBounds hLine hTotal).tsum_eq
      · unfold data
        rw [dite_eq_right hd]
        refine (tsum_congr fun v => ?_).trans (tsum_zero : (∑' v : I, (0 : ℂ)) = 0)
        change orderedFieldRoot G U (e v) (.inr (.inr ⟨r,b⟩)) f (a v) (Y v ∘ Sum.inl) * test v = 0
        have hZero (F : Fin (r+2) → Raw) :
            sourceRGRawColorContraction G (r+2) b F f (a v) (Y v ∘ Sum.inl) = 0 := by
          unfold sourceRGRawColorContraction sourceRGRawSector
          split
          · rename_i h
            exact (hd h.symm).elim
          · rfl
        simp [orderedFieldRoot, allocate, hZero]
  let S : Set RouteBContractedRoot := {root | (E root).2.val.external = f}
  have hSupport : Function.support (fun root => data (E root)) ⊆ S := by
    intro b hb
    by_contra h
    exact hb (dite_eq_right h)
  let F := routeBContractedRootDegreeEquiv f
  let R (b : Σ k : RouteBContractedDegreeKey, RouteBFixedDegreeDatum k.2.val f) :=
    routeBConservedAllocatedRead D z j B b.2.val
      (α ∘ finCongr b.2.property.2.1) (u ∘ finCongr b.2.property.2.1) η col
  have hR (b : S) : data (E b.val) = R (F b) :=
    dite_eq_left b.property
  have hs : Summable (fun root : RouteBContractedRoot => ∑' v : I, raw (v, .inr root)) :=
    hMass.of_norm.prod_symm.prod.comp_injective Sum.inr_injective
  have hsR : Summable R := by
    apply F.summable_iff.mp
    have hSub : Summable (fun b : S => ∑' v : I, raw (v, .inr b.val)) :=
      hs.comp_injective Subtype.val_injective
    exact hSub.congr fun b => (hEach b.val).trans (hR b)
  change (∑' root : RouteBContractedRoot, ∑' v : I, raw (v, .inr root)) = _
  rw [tsum_congr hEach, ← tsum_subtype_eq_of_support_subset hSupport, tsum_congr hR]
  exact (F.tsum_eq R).trans (hsR.tsum_sigma' (fun k => hsR.sigma_factor k))

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

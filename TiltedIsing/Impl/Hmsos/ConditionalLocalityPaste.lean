-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Hmsos.ConditionalLocalityGeometry

/-! # Direct cut-and-paste on periodic one-step states

Source: §6.3.1 [`sec:hmsos-reconstruction`]. This module records the state-level paste
identity used by the local kernel comparison. The paste itself is defined on cube
configurations; the support is used only to certify that it agrees with the already proved
fixed-support fiber replacement. -/

@[expose] public section
namespace TiltedIsing.Impl.Hmsos

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris TiltedIsing.Impl.RG
open TiltedIsing.Impl.Sos
open scoped Classical

theorem diagonalShiftSpin_fiberEnds (k : ℤ) (i : Fin 3)
    (σ : Cube → Bool) (hσ : HasFiberEnds i σ) :
    HasFiberEnds i (diagonalShiftSpin k σ) := by
  intro c
  let d := c + (k, k, k)
  obtain ⟨⟨L, hL⟩, ⟨R, hR⟩⟩ := hσ d
  have hcoord (z : ℤ) :
      setCubeCoord c i z + (k, k, k) = setCubeCoord d i (z + k) := by
    fin_cases i <;> ext <;>
      simp [d, setCubeCoord, cubeCoord, TiltedIsing.unitVec, Prod.add_def,
        Prod.sub_def] <;> omega
  change HasEnds (fun z => σ (setCubeCoord c i z + (k, k, k)))
  refine ⟨⟨L - k, ?_⟩, ⟨R - k, ?_⟩⟩
  · intro z hz
    have htarget := hL (z + k) (by omega)
    change σ (setCubeCoord d i (z + k)) = true at htarget
    calc
      σ (setCubeCoord c i z + (k, k, k)) = σ (setCubeCoord d i (z + k)) :=
        congrArg σ (hcoord z)
      _ = true := htarget
  · intro z hz
    have htarget := hR (z + k) (by omega)
    change σ (setCubeCoord d i (z + k)) = false at htarget
    calc
      σ (setCubeCoord c i z + (k, k, k)) = σ (setCubeCoord d i (z + k)) :=
        congrArg σ (hcoord z)
      _ = false := htarget

/-- Pulling back a periodic reference by a common diagonal lift remains a periodic reference. -/
noncomputable def hmsosShiftReference
    {n Θ₁ Θ₂ : ℕ+} (φ : PeriodicFootprintReference n Θ₁ Θ₂) (k : ℤ) :
    PeriodicFootprintReference n Θ₁ Θ₂ := by
  refine ⟨diagonalShiftSpin k φ.spin, ?_, ?_, ?_⟩
  · intro c i hc
    have hc' : φ.spin (c + (k, k, k)) = true := by simpa [diagonalShiftSpin] using hc
    have hcoord : c - TiltedIsing.unitVec i + (k, k, k) =
        (c + (k, k, k)) - TiltedIsing.unitVec i := by
      ext <;> simp [TiltedIsing.unitVec, Prod.add_def, Prod.sub_def] <;> omega
    change φ.spin (c - TiltedIsing.unitVec i + (k, k, k)) = true
    rw [hcoord]
    exact φ.monotone (c + (k, k, k)) i hc'
  · exact fun i => diagonalShiftSpin_fiberEnds k i φ.spin (φ.ends i)
  · intro c γ hγ
    change φ.spin (c + γ + (k, k, k)) = φ.spin (c + (k, k, k))
    rw [show c + γ + (k, k, k) = (c + (k, k, k)) + γ by
      ext <;> simp [Prod.add_def] <;> omega]
    exact φ.periodic _ _ hγ

/-- The common-lift pullback shifts the sorting height by the source diagonal rule. -/
theorem hmsosShiftReference_height
    {n Θ₁ Θ₂ : ℕ+} (φ : PeriodicFootprintReference n Θ₁ Θ₂) (k : ℤ)
    (x : HexCoord) :
    (hmsosShiftReference φ k).height x = diagonalShiftHeight k φ.height x := by
  have hcharge := charge_shift (fiber 0 φ.spin (0, x.1 + k, x.2 + k))
    (φ.ends 0 (0, x.1 + k, x.2 + k)) (-k)
  have hcharge' : charge (fun z => φ.spin (z + k, x.1 + k, x.2 + k)) =
      charge (fun z => φ.spin (z, x.1 + k, x.2 + k)) - k := by
    have hbase : fiber 0 φ.spin (0, x.1 + k, x.2 + k) =
        (fun z => φ.spin (z, x.1 + k, x.2 + k)) := by
      funext z
      rfl
    rw [hbase] at hcharge
    simpa [sub_eq_add_neg, neg_neg] using hcharge
  change charge (fun z => φ.spin (z + k, x.1 + k, x.2 + k)) =
    sortingHeight φ.spin (x + (k, k)) - k
  simpa [hmsosShiftReference, PeriodicFootprintReference.height,
    sortingHeight, diagonalShiftHeight, diagonalShiftSpin, column, Prod.add_def,
    Prod.sub_def] using hcharge'

/-- Sorting-coordinate spins commute with a common diagonal lift. -/
theorem hmsosShiftReference_sortSpin
    {n Θ₁ Θ₂ : ℕ+} (φ : PeriodicFootprintReference n Θ₁ Θ₂) (k : ℤ) :
    (hmsosShiftReference φ k).sortSpin = diagonalShiftSpin k φ.sortSpin := by
  funext c
  simp [hmsosShiftReference, PeriodicFootprintReference.sortSpin,
    diagonalShiftSpin, footprintSortCube, Prod.add_def]

/-- The quotient height of the shifted reference is the corresponding shifted quotient height. -/
theorem hmsosShiftReference_quotientHeight
    {n Θ₁ Θ₂ : ℕ+} (φ : PeriodicFootprintReference n Θ₁ Θ₂) (k : ℤ) :
    (hmsosShiftReference φ k).quotientHeight = quotientDiagonalShiftHeight
      (periodicFootprintQuotient n Θ₁ Θ₂) k φ.quotientHeight := by
  apply Subtype.ext
  apply funext
  intro x
  have hspin : (hmsosShiftReference φ k).sortSpin =
      sosSpin ((quotientDiagonalShiftHeight (periodicFootprintQuotient n Θ₁ Θ₂)
        k φ.quotientHeight).val) := by
    rw [hmsosShiftReference_sortSpin, ← φ.quotientHeight_spin]
    exact diagonalShiftSpin_sosSpin k φ.quotientHeight.val
  have hsort := (hmsosShiftReference φ k).quotientHeight_spin
  have hsame : sosSpin ((hmsosShiftReference φ k).quotientHeight).val =
      sosSpin ((quotientDiagonalShiftHeight (periodicFootprintQuotient n Θ₁ Θ₂)
        k φ.quotientHeight).val) := hsort.trans hspin
  have hcharge := congrArg (fun s : Cube → Bool => charge (column s x)) hsame
  have hleft : charge (column (sosSpin ((hmsosShiftReference φ k).quotientHeight).val) x) =
      ((hmsosShiftReference φ k).quotientHeight).val x := by
    change charge (fun z => decide (z < ((hmsosShiftReference φ k).quotientHeight).val x)) = _
    exact charge_graphColumn _
  have hright : charge (column (sosSpin
      ((quotientDiagonalShiftHeight (periodicFootprintQuotient n Θ₁ Θ₂)
        k φ.quotientHeight).val)) x) =
      (quotientDiagonalShiftHeight (periodicFootprintQuotient n Θ₁ Θ₂)
        k φ.quotientHeight).val x := by
    change charge (fun z => decide (z <
      (quotientDiagonalShiftHeight (periodicFootprintQuotient n Θ₁ Θ₂)
        k φ.quotientHeight).val x)) = _
    exact charge_graphColumn _
  rw [hleft, hright] at hcharge
  exact hcharge

/-- Paste a state into a cube-column region and use the target reference outside it. -/
noncomputable def hmsosCubeMaskPaste {Q : FiniteTransverseQuotient}
    (g : QuotientPeriodicHeight Q) (M : Set Cube) (σ : Cube → Bool) : Cube → Bool :=
  fun c => if c ∈ M then σ c else sosSpin g.1 c

/-- The direct cube mask paste is the periodic exterior replacement on its exact quotient
disagreement support. -/
theorem hmsosCubeMaskPaste_eq_periodicReplaceExterior {Q : FiniteTransverseQuotient}
    (h g : QuotientPeriodicHeight Q) (σ : QuotientOneStepFiber Q h)
    (D : Finset (TransverseQuotientSites Q)) (M : Set Cube)
    (hsupport : quotientFiberDefectSupport Q h σ = (D : Set _))
    (hretain : ∀ c, QuotientAddGroup.mk (squareOfCube c) ∈ D → c ∈ M)
    (href : ∀ c, c ∈ M → QuotientAddGroup.mk (squareOfCube c) ∉ D →
      sosSpin h.1 c = sosSpin g.1 c) :
    hmsosCubeMaskPaste g M σ.1 =
      periodicReplaceExterior g.1 (quotientSupportLift Q (D : Set _)) σ.1 := by
  classical
  funext c
  by_cases hcD : QuotientAddGroup.mk (squareOfCube c) ∈ D
  · have hcM : c ∈ M := hretain c hcD
    simp [hmsosCubeMaskPaste, hcM, periodicReplaceExterior, quotientSupportLift, hcD]
  · by_cases hcM : c ∈ M
    · have hnot : squareOfCube c ∉ PlaneDiffSupport σ.1 h.1 := by
        rw [quotientFiberDefectSupport_lift_set Q h σ, hsupport]
        simpa [quotientSupportLift] using hcD
      have hsame := eq_sosSpin_of_not_mem_diffSupport hnot
      have hrefc := href c hcM hcD
      simp [hmsosCubeMaskPaste, hcM, periodicReplaceExterior, quotientSupportLift,
        hcD, hsame, hrefc]
    · simp [hmsosCubeMaskPaste, hcM, periodicReplaceExterior, quotientSupportLift, hcD]

/-- Exterior replacement preserves both transverse monotonicity tests for the direct paste. -/
theorem hmsosCubeMaskPaste_hmsosLocalMonotonicity_iff {Q : FiniteTransverseQuotient}
    (h g : QuotientPeriodicHeight Q) (σ : QuotientOneStepFiber Q h)
    (D : Finset (TransverseQuotientSites Q)) (M : Set Cube)
    (hsupport : quotientFiberDefectSupport Q h σ = (D : Set _))
    (hlocal : ∀ x, x ∈ nbhd1 (quotientSupportLift Q (D : Set _)) →
      h.1 x = g.1 x)
    (hretain : ∀ c, QuotientAddGroup.mk (squareOfCube c) ∈ D → c ∈ M)
    (href : ∀ c, c ∈ M → QuotientAddGroup.mk (squareOfCube c) ∉ D →
      sosSpin h.1 c = sosSpin g.1 c)
    (hbase : HMSOSLocalMonotonicity (sosSpin h.1))
    (htarget : HMSOSLocalMonotonicity (sosSpin g.1)) :
    HMSOSLocalMonotonicity (hmsosCubeMaskPaste g M σ.1) ↔
      HMSOSLocalMonotonicity σ.1 := by
  rw [hmsosCubeMaskPaste_eq_periodicReplaceExterior h g σ D M hsupport hretain href]
  have hs : PlaneDiffSupport σ.1 h.1 = quotientSupportLift Q (D : Set _) := by
    rw [quotientFiberDefectSupport_lift_set Q h σ, hsupport]
  exact periodicReplaceExterior_hmsos_iff h.1 g.1
    (quotientSupportLift Q (D : Set _)) σ.1 hs hlocal hbase htarget

/-- A cut-and-paste state belongs to the target one-step fiber when its retained part contains
the complete disagreement support, and the references agree on the rest of the cut region.
The three fiber constraints are quotient periodicity, `PlaneNoBubble`, and the per-column charge
identity from `QuotientOneStepFiber` (§6.3.1 [`sec:hmsos-reconstruction`]). -/
noncomputable def hmsosCubeMaskPaste_mem_quotientOneStepFiber {Q : FiniteTransverseQuotient}
    (h g : QuotientPeriodicHeight Q)
    (σ : QuotientOneStepFiber Q h)
    (D : Finset (TransverseQuotientSites Q)) (M : Set Cube)
    (hsupport : quotientFiberDefectSupport Q h σ = (D : Set _))
    (hlocal : ∀ x, x ∈ nbhd1 (quotientSupportLift Q (D : Set _)) →
      h.1 x = g.1 x)
    (hretain : ∀ c, QuotientAddGroup.mk (squareOfCube c) ∈ D → c ∈ M)
    (href : ∀ c, c ∈ M → QuotientAddGroup.mk (squareOfCube c) ∉ D →
      sosSpin h.1 c = sosSpin g.1 c) :
    QuotientOneStepFiber Q g := by
  classical
  let s : {τ : QuotientOneStepFiber Q h //
      quotientFiberDefectSupport Q h τ = (D : Set _)} := ⟨σ, hsupport⟩
  let replaced := quotientFiberReplaceExterior Q h g (D : Set _) hlocal s
  have hpaste : hmsosCubeMaskPaste g M σ.1 = replaced.1.1 := by
    have hraw := hmsosCubeMaskPaste_eq_periodicReplaceExterior h g σ D M
      hsupport hretain href
    change hmsosCubeMaskPaste g M σ.1 =
      periodicReplaceExterior g.1 (quotientSupportLift Q (D : Set _)) σ.1
    rw [hraw]
  refine ⟨hmsosCubeMaskPaste g M σ.1, ?_⟩
  rw [hpaste]
  exact replaced.1.2

/-- The direct mask paste has exactly the target disagreement support. -/
theorem hmsosCubeMaskPaste_support {Q : FiniteTransverseQuotient}
    (h g : QuotientPeriodicHeight Q) (σ : QuotientOneStepFiber Q h)
    (D : Finset (TransverseQuotientSites Q)) (M : Set Cube)
    (hsupport : quotientFiberDefectSupport Q h σ = (D : Set _))
    (hlocal : ∀ x, x ∈ nbhd1 (quotientSupportLift Q (D : Set _)) → h.1 x = g.1 x)
    (hretain : ∀ c, QuotientAddGroup.mk (squareOfCube c) ∈ D → c ∈ M)
    (href : ∀ c, c ∈ M → QuotientAddGroup.mk (squareOfCube c) ∉ D →
      sosSpin h.1 c = sosSpin g.1 c) :
    quotientFiberDefectSupport Q g
      (hmsosCubeMaskPaste_mem_quotientOneStepFiber h g σ D M hsupport hlocal
        hretain href) = (D : Set _) := by
  let τ := hmsosCubeMaskPaste_mem_quotientOneStepFiber h g σ D M hsupport hlocal
    hretain href
  have hs : PlaneDiffSupport σ.1 h.1 = quotientSupportLift Q (D : Set _) := by
    rw [quotientFiberDefectSupport_lift_set Q h σ, hsupport]
  have hpaste := hmsosCubeMaskPaste_eq_periodicReplaceExterior h g σ D M
    hsupport hretain href
  have hlift : PlaneDiffSupport τ.1 g.1 = quotientSupportLift Q (D : Set _) := by
    change PlaneDiffSupport (hmsosCubeMaskPaste g M σ.1) g.1 =
      quotientSupportLift Q (D : Set _)
    rw [hpaste]
    exact periodicReplaceExterior_support h.1 g.1 _ σ.1 hs
      (fun x hx => hlocal x (periodicSupport_mem_nbhd1 _ hx))
  exact quotientFiberDefectSupport_eq_of_lift Q g τ D hlift

/-- The direct paste preserves the quotient Boltzmann weight. This is the local-column energy
identity in the fixed-support replacement theorem (§6.3.1 [`sec:hmsos-reconstruction`]). -/
theorem hmsosCubeMaskPaste_weight_eq {Q : FiniteTransverseQuotient}
    (β : ℝ) (h g : QuotientPeriodicHeight Q) (σ : QuotientOneStepFiber Q h)
    (D : Finset (TransverseQuotientSites Q)) (M : Set Cube)
    (hsupport : quotientFiberDefectSupport Q h σ = (D : Set _))
    (hlocal : ∀ x, x ∈ nbhd1 (quotientSupportLift Q (D : Set _)) → h.1 x = g.1 x)
    (hretain : ∀ c, QuotientAddGroup.mk (squareOfCube c) ∈ D → c ∈ M)
    (href : ∀ c, c ∈ M → QuotientAddGroup.mk (squareOfCube c) ∉ D →
      sosSpin h.1 c = sosSpin g.1 c) :
    quotientFiberBoltzmannWeight β Q g
      (hmsosCubeMaskPaste_mem_quotientOneStepFiber h g σ D M hsupport hlocal
        hretain href) = quotientFiberBoltzmannWeight β Q h σ := by
  let s : {τ : QuotientOneStepFiber Q h //
      quotientFiberDefectSupport Q h τ = (D : Set _)} := ⟨σ, hsupport⟩
  have hpaste := hmsosCubeMaskPaste_eq_periodicReplaceExterior h g σ D M
    hsupport hretain href
  have hweight := quotientFiberExteriorEquiv_excess Q h g (D : Set _) hlocal s
  have hstate : hmsosCubeMaskPaste_mem_quotientOneStepFiber h g σ D M
      hsupport hlocal hretain href =
        (quotientFiberExteriorEquiv Q h g (D : Set _) hlocal s).val := by
    apply Subtype.ext
    funext c
    exact congrFun hpaste c
  rw [hstate]
  change Real.exp (-β *
      (quotientFiberExcess Q g (quotientFiberExteriorEquiv Q h g (D : Set _) hlocal s).val : ℝ)) =
    Real.exp (-β * (quotientFiberExcess Q h s.val : ℝ))
  rw [hweight]

/-- A local reference paste preserves the HMSOS radius cutoff. The footprint of every component
is compared on its full two-step neighborhood, so the target reference sees the same component
footprint inside the same ball (§6.3.1 [`sec:hmsos-reconstruction`]). -/
theorem hmsosCubeMaskPaste_preserves_radiusTruncatedState {n Θ₁ Θ₂ : ℕ+}
    (φ ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (o : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (r ρ : ℕ) (hrρ : r ≤ ρ)
    (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight)
    (hσ : HmsosRadiusTruncatedState φ o r σ)
    (hlocal : ∀ x : HexCoord,
      hmsosReferenceSiteVertex φ (QuotientAddGroup.mk x) ∈ hmsosReferenceBall o ρ →
        ψ.height x = φ.height x)
    (U : Finset (TransverseTorus n Θ₁ Θ₂)) (M : Set Cube)
    (hsupport : quotientFiberDefectSupport (periodicFootprintQuotient n Θ₁ Θ₂)
      φ.quotientHeight σ = (U : Set (TransverseTorus n Θ₁ Θ₂)))
    (hsupportFinset : quotientFiberDefectSupportFinset
      (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight σ = U)
    (hlocalFiber : ∀ x, x ∈ nbhd1 (quotientSupportLift
      (periodicFootprintQuotient n Θ₁ Θ₂)
        (U : Set (TransverseTorus n Θ₁ Θ₂))) →
        φ.quotientHeight.val x = ψ.quotientHeight.val x)
    (hretain : ∀ c, QuotientAddGroup.mk (squareOfCube c) ∈ U → c ∈ M)
    (href : ∀ c, c ∈ M → QuotientAddGroup.mk (squareOfCube c) ∉ U →
      sosSpin φ.quotientHeight.val c = sosSpin ψ.quotientHeight.val c)
    : HmsosRadiusTruncatedState ψ o r
      (hmsosCubeMaskPaste_mem_quotientOneStepFiber φ.quotientHeight ψ.quotientHeight σ
        U M hsupport hlocalFiber hretain href) := by
  classical
  let Q := periodicFootprintQuotient n Θ₁ Θ₂
  have hlocalR : ∀ x : HexCoord,
      hmsosReferenceSiteVertex φ (QuotientAddGroup.mk x) ∈ hmsosReferenceBall o r →
        ψ.height (x + (0, 0)) = φ.height x + 0 := by
    intro x hx
    have hxρ := hmsosReferenceBall_mono o hrρ hx
    simpa [Prod.add_def] using hlocal x hxρ
  have hlocalFoot := hmsosLocalHeight_eq_on_truncatedFiberSupportNeighborhood
    φ ψ 0 o r σ hσ hlocalR
  let τ := hmsosCubeMaskPaste_mem_quotientOneStepFiber φ.quotientHeight ψ.quotientHeight σ
    U M hsupport hlocalFiber hretain href
  have hbase : HMSOSLocalMonotonicity (sosSpin φ.quotientHeight.val) := by
    rw [φ.quotientHeight_spin]
    exact hmsosLocalMonotonicity_of_monotone3 φ.sortSpin φ.sortSpin_monotone
  have htarget : HMSOSLocalMonotonicity (sosSpin ψ.quotientHeight.val) := by
    rw [ψ.quotientHeight_spin]
    exact hmsosLocalMonotonicity_of_monotone3 ψ.sortSpin ψ.sortSpin_monotone
  have hmono : HMSOSLocalMonotonicity τ.1 := by
    apply (hmsosCubeMaskPaste_hmsosLocalMonotonicity_iff
      φ.quotientHeight ψ.quotientHeight σ U M hsupport hlocalFiber hretain href hbase htarget).2
    exact hσ.1
  have hsupportτ := hmsosCubeMaskPaste_support φ.quotientHeight ψ.quotientHeight σ
    U M hsupport hlocalFiber hretain href
  have hUτ : quotientFiberDefectSupportFinset Q ψ.quotientHeight τ = U := by
    apply Finset.coe_injective
    simpa [quotientFiberDefectSupportFinset, Set.Finite.coe_toFinset] using hsupportτ
  refine ⟨hmono, ?_⟩
  intro D hD
  have hDsrc : D ∈ quotientSupportComponentFamily Q U := by
    change D ∈ quotientSupportComponentFamily Q
      (quotientFiberDefectSupportFinset Q ψ.quotientHeight τ) at hD
    rw [hUτ] at hD
    exact hD
  have hDsrc' : D ∈ quotientSupportComponentFamily Q
      (quotientFiberDefectSupportFinset Q φ.quotientHeight σ) := by
    rw [hsupportFinset]
    exact hDsrc
  have hfoot := hσ.2 D hDsrc'
  have hheightD := hmsosLocalHeight_eq_on_footprintNeighborhood φ ψ 0 D o r hfoot hlocalR
  have hpattern := periodicReference_footprintPattern_translate_of_localHeight
    φ ψ D 0 hheightD
  have hDzero : periodicLocalitySupportTranslation 0 D = D := by
    have hcol : periodicLocalityColumnTranslation (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) 0 =
        Equiv.refl _ := by
      ext v
      change v + QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂)
        (0 : HexCoord) = v
      rw [QuotientAddGroup.mk_zero, add_zero]
    dsimp [periodicLocalitySupportTranslation]
    rw [hcol]
    simp [finsetImageEquiv]
    rfl
  rw [hDzero] at hpattern
  intro t ht
  rw [hpattern] at ht
  exact hfoot t ht

/-- The exact quotient-support subtype is the finite support carrier used by the truncated gas. -/
theorem hmsosCubeMaskPaste_supportFinset_spec {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight) :
    quotientFiberDefectSupport (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight σ =
      (quotientFiberDefectSupportFinset (periodicFootprintQuotient n Θ₁ Θ₂)
        φ.quotientHeight σ : Set _) := by
  exact (Set.Finite.coe_toFinset
    (quotientFiberDefectSupport_finite _ φ.quotientHeight σ)).symm

/-- Local equality of sorting heights gives equality of the quotient reference heights. -/
theorem hmsosCubeMaskPaste_quotientHeight_eq_of_height {n Θ₁ Θ₂ : ℕ+}
    (φ ψ : PeriodicFootprintReference n Θ₁ Θ₂) (x : HexCoord)
    (hh : ψ.height x = φ.height x) :
    φ.quotientHeight.val x = ψ.quotientHeight.val x := by
  have hspin (z : ℤ) : ψ.sortSpin (x.1, x.2, z) = φ.sortSpin (x.1, x.2, z) := by
    have hh0 : ψ.height (squareOfCube (x.1, x.2, z) + (0, 0)) =
        φ.height (squareOfCube (x.1, x.2, z)) + 0 := by
      simpa [squareOfCube, Prod.add_def] using hh
    have h := hmsosPeriodicReference_spin_shift_of_height φ ψ 0 (x.1, x.2, z) hh0
    simpa [Prod.add_def] using h
  change TiltedIsing.columnHeight φ.sortSpin x = TiltedIsing.columnHeight ψ.sortSpin x
  unfold TiltedIsing.columnHeight
  have hpos : {z : ℤ | 0 ≤ z ∧ φ.sortSpin (x.1, x.2, z) = true} =
      {z : ℤ | 0 ≤ z ∧ ψ.sortSpin (x.1, x.2, z) = true} := by
    ext z
    simp [hspin z]
  have hneg : {z : ℤ | z < 0 ∧ φ.sortSpin (x.1, x.2, z) = false} =
      {z : ℤ | z < 0 ∧ ψ.sortSpin (x.1, x.2, z) = false} := by
    ext z
    simp [hspin z]
  rw [hpos, hneg]

/-- Radius truncation makes the two reference heights agree on the complete quotient
replacement neighborhood of the state support. -/
theorem hmsosCubeMaskPaste_localFiberEq_of_localHeight {n Θ₁ Θ₂ : ℕ+}
    (φ ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (o : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (r : ℕ)
    (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight)
    (hσ : HmsosRadiusTruncatedState φ o r σ)
    (hlocal : ∀ x : HexCoord,
      hmsosReferenceSiteVertex φ (QuotientAddGroup.mk x) ∈ hmsosReferenceBall o r →
        ψ.height x = φ.height x) :
    ∀ x, x ∈ nbhd1 (quotientSupportLift (periodicFootprintQuotient n Θ₁ Θ₂)
      (quotientFiberDefectSupportFinset (periodicFootprintQuotient n Θ₁ Θ₂)
        φ.quotientHeight σ : Set _)) →
      φ.quotientHeight.val x = ψ.quotientHeight.val x := by
  have hlocal0 : ∀ x : HexCoord,
      hmsosReferenceSiteVertex φ (QuotientAddGroup.mk x) ∈ hmsosReferenceBall o r →
        ψ.height (x + (0, 0)) = φ.height x + 0 := by
    intro x hx
    simpa [Prod.add_def] using hlocal x hx
  have hlocalFoot := hmsosLocalHeight_eq_on_truncatedFiberSupportNeighborhood
    φ ψ 0 o r σ hσ hlocal0
  intro x hx
  have hstar := hmsos_quotientSupportLift_nbhd1_site_mem_star
    (periodicFootprintQuotient n Θ₁ Θ₂)
    (quotientFiberDefectSupportFinset (periodicFootprintQuotient n Θ₁ Θ₂)
      φ.quotientHeight σ : Set _) x hx
  have hfootN := hmsosSupportStar_subset_footprintNeighborhood
    (quotientFiberDefectSupportFinset (periodicFootprintQuotient n Θ₁ Θ₂)
      φ.quotientHeight σ) hstar
  have hh := hlocalFoot x hfootN
  have hh0 : ψ.height x = φ.height x := by simpa [Prod.add_def] using hh
  exact hmsosCubeMaskPaste_quotientHeight_eq_of_height φ ψ x hh0

/-- Every defect cube is retained by the paste mask when its transverse base is supported. -/
theorem hmsosCubeMaskPaste_retain_of_radiusTruncated {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (o : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (r : ℕ)
    (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight)
    (hσ : HmsosRadiusTruncatedState φ o r σ) :
    ∀ c, QuotientAddGroup.mk (squareOfCube c) ∈
      (quotientFiberDefectSupportFinset (periodicFootprintQuotient n Θ₁ Θ₂)
        φ.quotientHeight σ : Set
          (TransverseQuotientSites (periodicFootprintQuotient n Θ₁ Θ₂))) →
      c ∈ hmsosCubeColumnMask φ o r := by
  intro c hc
  obtain ⟨D, hD, hcD⟩ := hmsos_mem_componentFamily
    (quotientFiberDefectSupportFinset (periodicFootprintQuotient n Θ₁ Θ₂)
      φ.quotientHeight σ) hc
  exact hmsosReferenceSiteVertex_mem_ball_of_star φ D o r (hσ.2 D hD)
    (hmsosQuotientSupportStarNeighborhood_mem_of_mem
      (periodicFootprintQuotient n Θ₁ Θ₂) (D : Set _) hcD)

/-- Reference spins coincide on the retained paste region away from the exact defect support. -/
theorem hmsosCubeMaskPaste_referenceSpinEq_of_localHeight {n Θ₁ Θ₂ : ℕ+}
    (φ ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (o : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (r : ℕ)
    (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight)
    (hlocal : ∀ x : HexCoord,
      hmsosReferenceSiteVertex φ (QuotientAddGroup.mk x) ∈ hmsosReferenceBall o r →
        ψ.height x = φ.height x) :
    ∀ c, c ∈ hmsosCubeColumnMask φ o r →
      QuotientAddGroup.mk (squareOfCube c) ∉
        (quotientFiberDefectSupportFinset (periodicFootprintQuotient n Θ₁ Θ₂)
          φ.quotientHeight σ : Set
            (TransverseQuotientSites (periodicFootprintQuotient n Θ₁ Θ₂))) →
      sosSpin φ.quotientHeight.val c = sosSpin ψ.quotientHeight.val c := by
  intro c hcM hcD
  have hh := hlocal (squareOfCube c) hcM
  have hheight : ψ.height (squareOfCube c + (0, 0)) =
      φ.height (squareOfCube c) + 0 := by
    simpa [Prod.add_def] using hh
  have hspin := hmsosPeriodicReference_spin_shift_of_height φ ψ 0 c hheight
  rw [φ.quotientHeight_spin, ψ.quotientHeight_spin]
  simpa [Prod.add_def] using hspin.symm

/-- If two references agree throughout the source radius ball, direct pasting preserves the
radius-truncated state. The full source comparison supplies this agreement from its larger
radius-`r+C` hypothesis (§6.3.1 [`sec:hmsos-reconstruction`]). -/
theorem hmsosCubeMaskPaste_preserves_radiusTruncatedState_of_localHeight
    {n Θ₁ Θ₂ : ℕ+} (φ ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (o : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (r : ℕ)
    (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight)
    (hσ : HmsosRadiusTruncatedState φ o r σ)
    (hlocal : ∀ x : HexCoord,
      hmsosReferenceSiteVertex φ (QuotientAddGroup.mk x) ∈ hmsosReferenceBall o r →
        ψ.height x = φ.height x) :
    HmsosRadiusTruncatedState ψ o r
      (hmsosCubeMaskPaste_mem_quotientOneStepFiber φ.quotientHeight ψ.quotientHeight σ
        (quotientFiberDefectSupportFinset (periodicFootprintQuotient n Θ₁ Θ₂)
          φ.quotientHeight σ)
        (hmsosCubeColumnMask φ o r)
        (hmsosCubeMaskPaste_supportFinset_spec φ σ)
        (hmsosCubeMaskPaste_localFiberEq_of_localHeight φ ψ o r σ hσ hlocal)
        (hmsosCubeMaskPaste_retain_of_radiusTruncated φ o r σ hσ)
        (hmsosCubeMaskPaste_referenceSpinEq_of_localHeight φ ψ o r σ hlocal)) := by
  exact hmsosCubeMaskPaste_preserves_radiusTruncatedState φ ψ o r r le_rfl σ hσ hlocal
    (quotientFiberDefectSupportFinset (periodicFootprintQuotient n Θ₁ Θ₂)
      φ.quotientHeight σ)
    (hmsosCubeColumnMask φ o r)
    (hmsosCubeMaskPaste_supportFinset_spec φ σ)
    rfl
    (hmsosCubeMaskPaste_localFiberEq_of_localHeight φ ψ o r σ hσ hlocal)
    (hmsosCubeMaskPaste_retain_of_radiusTruncated φ o r σ hσ)
    (hmsosCubeMaskPaste_referenceSpinEq_of_localHeight φ ψ o r σ hlocal)

/-- A common mask retaining the radius balls of both reference surfaces. -/
def hmsosCubeMaskPaste_commonMask {n Θ₁ Θ₂ : ℕ+}
    (φ ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (o : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (r : ℕ) : Set Cube :=
  hmsosCubeColumnMask φ o r ∪ hmsosCubeColumnMask ψ o r

/-- Agreement of two references on both radius balls gives equality of their truncated fiber
state spaces by the direct mask paste. The same mask is used in both directions, and each map
preserves the full disagreement support and quotient weight. -/
noncomputable def hmsosCubeMaskPasteRadiusEquiv {n Θ₁ Θ₂ : ℕ+}
    (φ ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (o : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (r ρ : ℕ) (hrρ : r ≤ ρ)
    (hlocal : ∀ x : HexCoord,
      hmsosReferenceSiteVertex φ (QuotientAddGroup.mk x) ∈ hmsosReferenceBall o ρ ∨
        hmsosReferenceSiteVertex ψ (QuotientAddGroup.mk x) ∈ hmsosReferenceBall o ρ →
        ψ.height x = φ.height x) :
    {σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight //
      HmsosRadiusTruncatedState φ o r σ} ≃
    {τ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) ψ.quotientHeight //
      HmsosRadiusTruncatedState ψ o r τ} := by
  classical
  let M := hmsosCubeMaskPaste_commonMask φ ψ o r
  have hlocalφ : ∀ x : HexCoord,
      hmsosReferenceSiteVertex φ (QuotientAddGroup.mk x) ∈ hmsosReferenceBall o r →
        ψ.height x = φ.height x := by
    intro x hx
    exact hlocal x (Or.inl (hmsosReferenceBall_mono o hrρ hx))
  have hlocalψ : ∀ x : HexCoord,
      hmsosReferenceSiteVertex ψ (QuotientAddGroup.mk x) ∈ hmsosReferenceBall o r →
        φ.height x = ψ.height x := by
    intro x hx
    exact (hlocal x (Or.inr (hmsosReferenceBall_mono o hrρ hx))).symm
  have hlocalφρ : ∀ x : HexCoord,
      hmsosReferenceSiteVertex φ (QuotientAddGroup.mk x) ∈ hmsosReferenceBall o ρ →
        ψ.height x = φ.height x := fun x hx => hlocal x (Or.inl hx)
  have hlocalψρ : ∀ x : HexCoord,
      hmsosReferenceSiteVertex ψ (QuotientAddGroup.mk x) ∈ hmsosReferenceBall o ρ →
        φ.height x = ψ.height x := fun x hx => (hlocal x (Or.inr hx)).symm
  have hlocalM : ∀ c, c ∈ M → ψ.height (squareOfCube c) = φ.height (squareOfCube c) := by
    intro c hc
    rcases Set.mem_or_mem_of_mem_union hc with hcφ | hcψ
    · exact hlocal (squareOfCube c)
        (Or.inl (hmsosReferenceBall_mono o hrρ hcφ))
    · exact hlocal (squareOfCube c)
        (Or.inr (hmsosReferenceBall_mono o hrρ hcψ))
  refine {
    toFun := fun s => by
      let U := quotientFiberDefectSupportFinset (periodicFootprintQuotient n Θ₁ Θ₂)
        φ.quotientHeight s.val
      have hsupport := hmsosCubeMaskPaste_supportFinset_spec φ s.val
      have hlocalFiber := hmsosCubeMaskPaste_localFiberEq_of_localHeight
        φ ψ o r s.val s.property hlocalφ
      have hretain : ∀ c, QuotientAddGroup.mk (squareOfCube c) ∈
          (U : Set (TransverseQuotientSites (periodicFootprintQuotient n Θ₁ Θ₂))) → c ∈ M := by
        intro c hc
        exact Set.mem_union_left _
          (hmsosCubeMaskPaste_retain_of_radiusTruncated φ o r s.val s.property c hc)
      have href : ∀ c, c ∈ M → QuotientAddGroup.mk (squareOfCube c) ∉
          (U : Set (TransverseQuotientSites (periodicFootprintQuotient n Θ₁ Θ₂))) →
          sosSpin φ.quotientHeight.val c = sosSpin ψ.quotientHeight.val c := by
        intro c hcM hcD
        have hh := hlocalM c hcM
        have hh0 : ψ.height (squareOfCube c + (0, 0)) =
            φ.height (squareOfCube c) + 0 := by
          simpa [Prod.add_def] using hh
        have hspin := hmsosPeriodicReference_spin_shift_of_height φ ψ 0 c hh0
        rw [φ.quotientHeight_spin, ψ.quotientHeight_spin]
        simpa [Prod.add_def] using hspin.symm
      let τ := hmsosCubeMaskPaste_mem_quotientOneStepFiber φ.quotientHeight ψ.quotientHeight
        s.val U M hsupport hlocalFiber hretain href
      have htrunc := hmsosCubeMaskPaste_preserves_radiusTruncatedState φ ψ o r ρ hrρ
        s.val s.property hlocalφρ U M hsupport rfl hlocalFiber hretain href
      exact ⟨τ, htrunc⟩
    invFun := fun s => by
      let U := quotientFiberDefectSupportFinset (periodicFootprintQuotient n Θ₁ Θ₂)
        ψ.quotientHeight s.val
      have hsupport := hmsosCubeMaskPaste_supportFinset_spec ψ s.val
      have hlocalFiber := hmsosCubeMaskPaste_localFiberEq_of_localHeight
        ψ φ o r s.val s.property hlocalψ
      have hretain : ∀ c, QuotientAddGroup.mk (squareOfCube c) ∈
          (U : Set (TransverseQuotientSites (periodicFootprintQuotient n Θ₁ Θ₂))) → c ∈ M := by
        intro c hc
        exact Set.mem_union_right _
          (hmsosCubeMaskPaste_retain_of_radiusTruncated ψ o r s.val s.property c hc)
      have href : ∀ c, c ∈ M → QuotientAddGroup.mk (squareOfCube c) ∉
          (U : Set (TransverseQuotientSites (periodicFootprintQuotient n Θ₁ Θ₂))) →
          sosSpin ψ.quotientHeight.val c = sosSpin φ.quotientHeight.val c := by
        intro c hcM hcD
        have hh := (hlocalM c hcM).symm
        have hh0 : φ.height (squareOfCube c + (0, 0)) =
            ψ.height (squareOfCube c) + 0 := by
          simpa [Prod.add_def] using hh
        have hspin := hmsosPeriodicReference_spin_shift_of_height ψ φ 0 c hh0
        rw [ψ.quotientHeight_spin, φ.quotientHeight_spin]
        simpa [Prod.add_def] using hspin.symm
      let τ := hmsosCubeMaskPaste_mem_quotientOneStepFiber ψ.quotientHeight φ.quotientHeight
        s.val U M hsupport hlocalFiber hretain href
      have htrunc := hmsosCubeMaskPaste_preserves_radiusTruncatedState ψ φ o r ρ hrρ
        s.val s.property hlocalψρ U M hsupport rfl hlocalFiber hretain href
      exact ⟨τ, htrunc⟩
    left_inv := by
      intro s
      apply Subtype.ext
      apply Subtype.ext
      funext c
      by_cases hcM : c ∈ M
      · simp [hmsosCubeMaskPaste_mem_quotientOneStepFiber,
          hmsosCubeMaskPaste, hcM]
      · have hcφ : c ∉ hmsosCubeColumnMask φ o r := by
          intro hc
          exact hcM (Set.mem_union_left _ hc)
        have hsource := hmsosRadiusTruncatedState_eq_reference_outside_mask
          φ o r s.val s.property hcφ
        simp [hmsosCubeMaskPaste_mem_quotientOneStepFiber,
          hmsosCubeMaskPaste, hcM, hsource]
    right_inv := by
      intro s
      apply Subtype.ext
      apply Subtype.ext
      funext c
      by_cases hcM : c ∈ M
      · simp [hmsosCubeMaskPaste_mem_quotientOneStepFiber,
          hmsosCubeMaskPaste, hcM]
      · have hcψ : c ∉ hmsosCubeColumnMask ψ o r := by
          intro hc
          exact hcM (Set.mem_union_right _ hc)
        have hsource := hmsosRadiusTruncatedState_eq_reference_outside_mask
          ψ o r s.val s.property hcψ
        simp [hmsosCubeMaskPaste_mem_quotientOneStepFiber,
          hmsosCubeMaskPaste, hcM, hsource] }

/-- The radius-state paste bijection preserves the complete quotient Boltzmann weight. -/
theorem hmsosCubeMaskPasteRadiusEquiv_weight_eq {n Θ₁ Θ₂ : ℕ+}
    (β : ℝ) (φ ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (o : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (r ρ : ℕ) (hrρ : r ≤ ρ)
    (hlocal : ∀ x : HexCoord,
      hmsosReferenceSiteVertex φ (QuotientAddGroup.mk x) ∈ hmsosReferenceBall o ρ ∨
        hmsosReferenceSiteVertex ψ (QuotientAddGroup.mk x) ∈ hmsosReferenceBall o ρ →
        ψ.height x = φ.height x)
    (s : {σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight //
      HmsosRadiusTruncatedState φ o r σ}) :
    quotientFiberBoltzmannWeight β (periodicFootprintQuotient n Θ₁ Θ₂)
        ψ.quotientHeight
        (hmsosCubeMaskPasteRadiusEquiv φ ψ o r ρ hrρ hlocal s).val =
      quotientFiberBoltzmannWeight β (periodicFootprintQuotient n Θ₁ Θ₂)
        φ.quotientHeight s.val := by
  classical
  let Q := periodicFootprintQuotient n Θ₁ Θ₂
  let M := hmsosCubeMaskPaste_commonMask φ ψ o r
  let U := quotientFiberDefectSupportFinset Q φ.quotientHeight s.val
  have hlocalφ : ∀ x : HexCoord,
      hmsosReferenceSiteVertex φ (QuotientAddGroup.mk x) ∈ hmsosReferenceBall o r →
        ψ.height x = φ.height x := by
    intro x hx
    exact hlocal x (Or.inl (hmsosReferenceBall_mono o hrρ hx))
  have hsupport := hmsosCubeMaskPaste_supportFinset_spec φ s.val
  have hlocalFiber := hmsosCubeMaskPaste_localFiberEq_of_localHeight
    φ ψ o r s.val s.property hlocalφ
  have hretain : ∀ c, QuotientAddGroup.mk (squareOfCube c) ∈
      (U : Set (TransverseQuotientSites Q)) → c ∈ M := by
    intro c hc
    exact Set.mem_union_left _
      (hmsosCubeMaskPaste_retain_of_radiusTruncated φ o r s.val s.property c hc)
  have hlocalM : ∀ c, c ∈ M → ψ.height (squareOfCube c) = φ.height (squareOfCube c) := by
    intro c hc
    rcases Set.mem_or_mem_of_mem_union hc with hcφ | hcψ
    · exact hlocal (squareOfCube c)
        (Or.inl (hmsosReferenceBall_mono o hrρ hcφ))
    · exact hlocal (squareOfCube c)
        (Or.inr (hmsosReferenceBall_mono o hrρ hcψ))
  have href : ∀ c, c ∈ M → QuotientAddGroup.mk (squareOfCube c) ∉
      (U : Set (TransverseQuotientSites Q)) →
      sosSpin φ.quotientHeight.val c = sosSpin ψ.quotientHeight.val c := by
    intro c hcM hcD
    have hh := hlocalM c hcM
    have hh0 : ψ.height (squareOfCube c + (0, 0)) =
        φ.height (squareOfCube c) + 0 := by simpa [Prod.add_def] using hh
    have hspin := hmsosPeriodicReference_spin_shift_of_height φ ψ 0 c hh0
    rw [φ.quotientHeight_spin, ψ.quotientHeight_spin]
    simpa [Prod.add_def] using hspin.symm
  have hval : (hmsosCubeMaskPasteRadiusEquiv φ ψ o r ρ hrρ hlocal s).val =
      hmsosCubeMaskPaste_mem_quotientOneStepFiber φ.quotientHeight ψ.quotientHeight
        s.val U M hsupport hlocalFiber hretain href := by
    rfl
  rw [hval]
  exact hmsosCubeMaskPaste_weight_eq β φ.quotientHeight ψ.quotientHeight s.val U M
    hsupport hlocalFiber hretain href

/-- Exact-support states are carried bijectively by the mask paste. Its inverse is the same
construction with the two references exchanged. -/
noncomputable def hmsosCubeMaskPasteFiberEquiv {Q : FiniteTransverseQuotient}
    (h g : QuotientPeriodicHeight Q) (D : Finset (TransverseQuotientSites Q))
    (M : Set Cube)
    (hlocal : ∀ x, x ∈ nbhd1 (quotientSupportLift Q (D : Set _)) → h.1 x = g.1 x)
    (hretain : ∀ c, QuotientAddGroup.mk (squareOfCube c) ∈ D → c ∈ M)
    (href : ∀ c, c ∈ M → QuotientAddGroup.mk (squareOfCube c) ∉ D →
      sosSpin h.1 c = sosSpin g.1 c) :
    {σ : QuotientOneStepFiber Q h // quotientFiberDefectSupport Q h σ = (D : Set _)} ≃
      {σ : QuotientOneStepFiber Q g // quotientFiberDefectSupport Q g σ = (D : Set _)} :=
  { toFun := fun s =>
      ⟨hmsosCubeMaskPaste_mem_quotientOneStepFiber h g s.1 D M s.2 hlocal
          hretain href,
        hmsosCubeMaskPaste_support h g s.1 D M s.2 hlocal hretain href⟩
    invFun := fun s =>
      ⟨hmsosCubeMaskPaste_mem_quotientOneStepFiber g h s.1 D M s.2
          (fun x hx => (hlocal x hx).symm) hretain
          (fun c hcD hcM => (href c hcD hcM).symm),
        hmsosCubeMaskPaste_support g h s.1 D M s.2
          (fun x hx => (hlocal x hx).symm) hretain
          (fun c hcD hcM => (href c hcD hcM).symm)⟩
    left_inv := by
      intro s
      apply Subtype.ext
      apply Subtype.ext
      funext c
      by_cases hcM : c ∈ M
      · simp [hmsosCubeMaskPaste_mem_quotientOneStepFiber,
          hmsosCubeMaskPaste, hcM]
      · have hcD : QuotientAddGroup.mk (squareOfCube c) ∉ D := by
          intro hc
          exact hcM (hretain c hc)
        have hnot : squareOfCube c ∉ PlaneDiffSupport s.1.1 h.1 := by
          rw [quotientFiberDefectSupport_lift_set Q h s.1, s.2]
          simpa [quotientSupportLift] using hcD
        have hsource := eq_sosSpin_of_not_mem_diffSupport hnot
        simp [hmsosCubeMaskPaste_mem_quotientOneStepFiber,
          hmsosCubeMaskPaste, hcM, hsource]
    right_inv := by
      intro s
      apply Subtype.ext
      apply Subtype.ext
      funext c
      by_cases hcM : c ∈ M
      · simp [hmsosCubeMaskPaste_mem_quotientOneStepFiber,
          hmsosCubeMaskPaste, hcM]
      · have hcD : QuotientAddGroup.mk (squareOfCube c) ∉ D := by
          intro hc
          exact hcM (hretain c hc)
        have hnot : squareOfCube c ∉ PlaneDiffSupport s.1.1 g.1 := by
          rw [quotientFiberDefectSupport_lift_set Q g s.1, s.2]
          simpa [quotientSupportLift] using hcD
        have htarget := eq_sosSpin_of_not_mem_diffSupport hnot
        simp [hmsosCubeMaskPaste_mem_quotientOneStepFiber,
          hmsosCubeMaskPaste, hcM, htarget]
  }

/-- The exact-support paste equivalence preserves each state's Boltzmann weight. -/
theorem hmsosCubeMaskPasteFiberEquiv_weight {Q : FiniteTransverseQuotient}
    (β : ℝ) (h g : QuotientPeriodicHeight Q) (D : Finset (TransverseQuotientSites Q))
    (M : Set Cube)
    (hlocal : ∀ x, x ∈ nbhd1 (quotientSupportLift Q (D : Set _)) → h.1 x = g.1 x)
    (hretain : ∀ c, QuotientAddGroup.mk (squareOfCube c) ∈ D → c ∈ M)
    (href : ∀ c, c ∈ M → QuotientAddGroup.mk (squareOfCube c) ∉ D →
      sosSpin h.1 c = sosSpin g.1 c)
    (s : {σ : QuotientOneStepFiber Q h //
      quotientFiberDefectSupport Q h σ = (D : Set _)}) :
    quotientFiberBoltzmannWeight β Q g
      (hmsosCubeMaskPasteFiberEquiv h g D M hlocal hretain href s).val =
      quotientFiberBoltzmannWeight β Q h s.val := by
  have hpaste := hmsosCubeMaskPaste_eq_periodicReplaceExterior h g s.val D M
    s.property hretain href
  have hstate :
      (hmsosCubeMaskPasteFiberEquiv h g D M hlocal hretain href s).val =
        (quotientFiberExteriorEquiv Q h g (D : Set _) hlocal s).val := by
    apply Subtype.ext
    funext c
    exact congrFun hpaste c
  rw [hstate]
  change Real.exp (-β *
      (quotientFiberExcess Q g
        (quotientFiberExteriorEquiv Q h g (D : Set _) hlocal s).val : ℝ)) =
    Real.exp (-β * (quotientFiberExcess Q h s.val : ℝ))
  rw [quotientFiberExteriorEquiv_excess Q h g (D : Set _) hlocal s]

/-! ## `hmsosCubeMaskPaste_mem_quotientOneStepFiber`

Lean statement, verbatim:

```lean
theorem hmsosCubeMaskPaste_mem_quotientOneStepFiber {Q : FiniteTransverseQuotient}
    (h g : QuotientPeriodicHeight Q)
    (σ : QuotientOneStepFiber Q h)
    (D : Finset (TransverseQuotientSites Q)) (M : Set Cube)
    (hsupport : quotientFiberDefectSupport Q h σ = (D : Set _))
    (hlocal : ∀ x, x ∈ nbhd1 (quotientSupportLift Q (D : Set _)) →
      h.1 x = g.1 x)
    (hretain : ∀ c, QuotientAddGroup.mk (squareOfCube c) ∈ D → c ∈ M)
    (href : ∀ c, c ∈ M → QuotientAddGroup.mk (squareOfCube c) ∉ D →
      sosSpin h.1 c = sosSpin g.1 c) :
    QuotientOneStepFiber Q g
```

* Source and target reference heights: `h` and `g`.
* Source fiber state: `σ`.
* Defect support and cube-column paste region: `D` and `M`.
* Exact disagreement support: `hsupport`.
* Local reference agreement needed by the quotient fiber constraints: `hlocal`.
* Inclusion of every present defect cube in the retained paste region: `hretain`.
* Equality of the two reference spins on the retained region off the defect: `href`.
* Target quotient one-step fiber state: the conclusion.

-/

end TiltedIsing.Impl.Hmsos

end

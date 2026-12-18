-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardExpansion
import Mathlib.Tactic

/-! # `v ≠ 0`, `|τ| < 1`, `n_ω ≠ 0` at a selected member

For a member `Md: Packet8NativeSelectedDensityAt Mem R C` of the density estimates:

* `c_{r,ω} ≠ 0` as soon as `C d < m` where `m ≤ w_r` is a lower bound of the liquid edge weights
 (`c_close`: `‖c_{r,ω} - w_r e^{-iθ}‖ ≤ C d`);
* `n_ω(g) = packet9InitialDensity D g ω ≠ 0` for both chiralities (`initial_density_ne_zero`,
 `Packet9ReferenceRunReadsNative`, `R.field > 0`);
* `|τ| < 1` as soon as `|g| < 4πΔ`.

The weights are in a compact set of liquid weights (`CoefficientRgCompactLiquidWeightSet`), so `m`
is a constant before `β`; `d → 0` as `β → ∞` (the selector of `Packet8NativeTrajectoryAt`).
-/

@[expose] public section

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Height TiltedIsing.Impl.Reference Packet3 Lozenge Transfer
open scoped ComplexConjugate

/-- `c_{r,ω} ≠ 0` for `C d < m ≤ w_r`. -/
theorem packet8_density_coeff_ne_zero
    {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {ν : StationaryErgodicLozengeLaw}
    {d : ℝ} {T : Packet8NativeTrajectoryAt hb hx w d} {Mem : Packet8NativeSelectedMemberAt ν T}
    {R : Packet8ReferenceDensityHistory T.native} {C : ℝ}
    (Md : Packet8NativeSelectedDensityAt Mem R C) {m : ℝ} (hm0 : 0 < m)
    (hm : ∀ r, m ≤ coefficientRgLiquidEdgeWeight w r) (hCd : C * d < m) (r : Fin 3) (ω : Fin 2) :
    Md.c r ω ≠ 0 := by
  intro h0
  have hc := Md.c_close r ω
  simp only [h0, zero_sub, norm_neg] at hc
  rw [norm_mul, Complex.norm_real, Complex.norm_exp] at hc
  have hre : (Complex.I * ((heightTestAngle (packet8ModeMomentum
      (WithLp.toLp 2 ![(T.native.shell.p ω).1, (T.native.shell.p ω).2]))
      (honeycombNeighborCoord (0, 0) r) : ℝ) : ℂ)).re = 0 := by simp
  simp only [hre, Real.exp_zero, mul_one, Real.norm_eq_abs] at hc
  have := hm r
  rw [abs_of_pos (lt_of_lt_of_le hm0 this)] at hc
  linarith

/-- The initial densities `n_ω(g)` of both plane chiralities are nonzero at the coupling
`g = R.coupling T.quarticLimit`. -/
theorem packet8_initialDensity_ne_zero
    {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {ν : StationaryErgodicLozengeLaw}
    {d : ℝ} {T : Packet8NativeTrajectoryAt hb hx w d} {Mem : Packet8NativeSelectedMemberAt ν T}
    {R : Packet8ReferenceDensityHistory T.native} {C : ℝ}
    (Md : Packet8NativeSelectedDensityAt Mem R C)
    (hread : Packet9ReferenceRunReadsNative T.native R (R.coupling T.quarticLimit)) (ω : Bool) :
    packet9InitialDensity T.native (R.coupling T.quarticLimit) (packet8ChiralitySign ω) ≠ 0 := by
  set g := R.coupling T.quarticLimit with hg
  -- a lattice flavor with the plane chirality `ω`
  obtain ⟨f, hf⟩ := (packet9FlavorChirality_bijective T.native).2 ω
  have hchi : packet7C3Chirality (referenceLatticeOrientedFlavor T.native f) = packet8ChiralitySign ω := by
    cases ω with
    | true =>
      have := (packet9FlavorChirality_iff_packet7C3Chirality T.native f).1 hf
      simpa [packet8ChiralitySign] using this
    | false =>
      have hne : ¬ packet7C3Chirality (referenceLatticeOrientedFlavor T.native f) = 1 := fun h =>
        by
          have := (packet9FlavorChirality_iff_packet7C3Chirality T.native f).2 h
          rw [hf] at this; exact Bool.false_ne_true this
      rcases Int.units_eq_one_or (packet7C3Chirality (referenceLatticeOrientedFlavor T.native f)) with h | h
      · exact absurd h hne
      · simpa [packet8ChiralitySign] using h
  have hraw : packet7C3RawDensity T.native g 0 (packet8ChiralitySign ω) ≠ 0 := by
    have h1 := Md.initial_density_ne_zero f
    rw [(hread 0 f).2.2, hchi] at h1
    exact h1
  have hfield : packet7C3Field T.native g 1 ≠ 0 := by
    rw [← (hread 1 f).2.1]
    exact_mod_cast (R.field g 1).property.ne'
  unfold packet9InitialDensity packet7C3OutgoingDensity
  exact div_ne_zero hraw hfield

theorem abs_tau_lt_one (P : GMT20Parameters) {g : ℝ} (hg : |g| < 4 * Real.pi * P.discriminant) :
    |P.tau g| < 1 := by
  unfold GMT20Parameters.tau
  have hpos : 0 < 4 * Real.pi * P.discriminant :=
    mul_pos (by positivity) P.discriminant_pos'
  rw [abs_div, abs_neg, abs_of_pos hpos, div_lt_one hpos]
  exact hg

/-- The plane chirality of the lattice flavor `1` is the opposite of that of flavor `0`. -/
theorem packet9FlavorChirality_one (D : AdaptedInfraredCutoffData) :
    packet9FlavorChirality D 1 = !packet9FlavorChirality D 0 := by
  have hinj := (packet9FlavorChirality_bijective D).1
  have hne : packet9FlavorChirality D 1 ≠ packet9FlavorChirality D 0 := fun h =>
    absurd (hinj h) (by decide)
  cases h0 : packet9FlavorChirality D 0 <;> cases h1 : packet9FlavorChirality D 1 <;>
    simp_all

/-- **(At a selected member.)** The hypothesis `hW` of
`edgeSpectralExpansion_of_pointwiseDecomposition_twoTerm` for the Ward multiplier coupled by the
transported density coefficients `c' = packet9ChiralityTransport T.native Md.c`, in height
momentum: `a_i = s c_{i,0}` and `b_i = s' c_{i,1}` (the lattice flavors `0, 1`), with `s, s' ≠ 0`,
and `a_i ≠ 0` for every `i` as soon as `C d < m ≤ w_r` (large `β`), `|g| < 4πΔ`. -/
theorem packet8_hW_of_ward
    {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {ν : StationaryErgodicLozengeLaw}
    {d : ℝ} {T : Packet8NativeTrajectoryAt hb hx w d} {Mem : Packet8NativeSelectedMemberAt ν T}
    {R : Packet8ReferenceDensityHistory T.native} {C : ℝ}
    (Md : Packet8NativeSelectedDensityAt Mem R C)
    (hread : Packet9ReferenceRunReadsNative T.native R (R.coupling T.quarticLimit))
    (κ : Bool → ℂ) {m : ℝ} (hm0 : 0 < m) (hm : ∀ r, m ≤ coefficientRgLiquidEdgeWeight w r)
    (hCd : C * d < m)
    (hg : |R.coupling T.quarticLimit| < 4 * Real.pi * (packet7C3Parameters T.native).discriminant) :
    ∃ (Cw : Fin 3 → Fin 3 → ℂ) (s s' : ℂ) (K : ℝ), s ≠ 0 ∧ s' ≠ 0 ∧ 0 ≤ K ∧
      (∀ i, s * Md.c i 0 ≠ 0) ∧
      ∀ (i t : Fin 3) (p : HeightTestPlane), p ≠ 0 → ‖p‖ ≤ 1 →
        ‖packet8WardCoupled T.native (R.coupling T.quarticLimit) κ
            (packet9ChiralityTransport T.native Md.c) i t (p 0, -(p 1)) -
          (Cw i t +
            (s * Md.c i 0) * (s * Md.c t 0) *
              (conj (heightComplexForm (packet8HeightDispersionOfChart T.native) p) /
                heightComplexForm (packet8HeightDispersionOfChart T.native) p) +
            (s' * Md.c i 1) * (s' * Md.c t 1) *
              (heightComplexForm (packet8HeightDispersionOfChart T.native) p /
                conj (heightComplexForm (packet8HeightDispersionOfChart T.native) p)))‖ ≤
          K * ‖p‖ := by
  obtain ⟨Cw, s, s', K, hs, hs', hK, h⟩ := packet8WardCoupled_expansion T.native
    (R.coupling T.quarticLimit) κ (packet9ChiralityTransport T.native Md.c)
    (abs_tau_lt_one _ hg) (fun ω => packet8_initialDensity_ne_zero Md hread ω)
  have e0 : ∀ i, packet9ChiralityTransport T.native Md.c i (packet9FlavorChirality T.native 0) =
      Md.c i 0 := fun i => packet9ChiralityTransport_apply T.native Md.c i 0
  have e1 : ∀ i, packet9ChiralityTransport T.native Md.c i
      (!packet9FlavorChirality T.native 0) = Md.c i 1 := fun i => by
    rw [← packet9FlavorChirality_one]
    exact packet9ChiralityTransport_apply T.native Md.c i 1
  refine ⟨Cw, s, s', K, hs, hs', hK, fun i =>
    mul_ne_zero hs (packet8_density_coeff_ne_zero Md hm0 hm hCd i 0), ?_⟩
  intro i t p hp0 hp1
  have := h i t p hp0 hp1
  simpa only [e0, e1] using this

end TiltedIsing.Impl.RG.Weak51

# Claim-by-claim audit

Each row covers the indicated text and the corresponding claim in this table. The first group and Section 8 also cover the title, abstract and README. **Equal** means the definitions, hypotheses and constants agree, including a step inside a longer proof. **Weaker** means the text uses a special case or discards part of a bound. **Cited** identifies the source of a prior result. Historical credit, open questions, authorship, software versions and run measurements are separate from claims of proof. For the latter records see [REPLAY.md](REPLAY.md).

Read the [independent statements](lean/JointStatement.lean) and [proof matches](lean/JointCheck.lean) first. A bracketed key is a LaTeX label. JointStatement, JointCheck, the Interval files and Controls are directly under [lean](lean/). Other unprefixed files are in [Gap](lean/Gap) for §§1–6 and in [Near](lean/Near) for §7. Section 8 uses [Every](lean/Every). In the tables `H` abbreviates `Halfspace`, `T` means `Halfspace.Two`, `G` means `Gap.Halfspace.Two` and `J` means `Gap.Halfspace.Two.Test`. `W/` denotes the weight library's `lean/Half`, `N/` the renamed `.reg/RegNoise`, `R/` the renamed `.reg/RegHalf`. [The weight paper, 27 December 2026](https://github.com/ShrishPremkrishna/halfspace-two-over-pi/tree/10e8360b06c85a1f6429d9067019b78d89164671), and the first noise paper are P4 and N in the LaTeX source. The names of translated results are produced by the commands in Copy, so some names have no literal declaration line in the source.

## Abstract, introduction and README

| Relation | Claim | Declaration | File or citation |
|---|---|---|---|
| Equal | README notation, §1 cube, signs, threshold, first-level weight and noise polynomial | `Joint.linear`, `Joint.signAt`, `Joint.stability`, `Joint.levelOne`, `HalfspaceGap.sg`, `HalfspaceGap.lin`, `HalfspaceGap.mean`, `HalfspaceGap.coeff`, `HalfspaceGap.weight`, `HalfspaceGap.stab`, `HalfspaceGap.halfspace` | JointStatement, Final |
| Equal | First absolute moment, strictness and Euclidean normalization | `T.F`, `T.Strict`, `H.dot_self_eq` | W/Contact, W/Cube and the conversions in Final |
| Equal | [thm:noise] Theorem 1.1, abstract and README 1.1, all real thresholds, one fixed sign ±1, sum of squares one, strict inequality for 0 < r ≤ r₁ | `Joint.verifiedNearZero`, `HalfspaceGap.near_zero`, `Gap.near_zero`, `Gap.NearZeroGoal` | JointCheck, Final, NearZero |
| Equal | [thm:gap] Theorem 1.2 and README 1.2, ε > 0, unit normal, strict everywhere, at least one entry ≥ ε in absolute value | `Joint.verifiedGap`, `HalfspaceGap.gap`, `Gap.main` | JointCheck, Final, Main |
| Equal | [thm:stab] Theorem 1.3, abstract and README 1.3, every strict unit normal, absolute c > 0 | `Joint.verifiedFourthGain`, `HalfspaceGap.stability`, `Gap.stability` | JointCheck, Final, Stability |
| Equal | [thm:half] Theorem 1.4, abstract and README, any affine sign including zero weights, closed radius 10⁻²² | `Joint.verifiedNearHalf`, `IntervalChallenge.verified`, `Near.near_affine` | JointCheck, IntervalCheck, Near/Interval |
| Equal | Theorem 1.4, abstract and README, strict homogeneous unit margin β/10¹¹ | `Joint.verifiedStrictGain`, `Near.near_unit` | JointCheck, Near/Interval |
| Equal | [thm:center] Theorem 1.5 and README, threshold zero, unit normal and either fixed tie sign, β/51539607552 | `Joint.verifiedCenterGain`, `Near.surplus` | JointCheck, Near/Surplus |
| Cited | Earlier central estimate in §1 and README, arbitrary affine sign, (5/8)ⁿ/6 above 1/3 | [One-half paper](https://github.com/ShrishPremkrishna/halfspace-noise-half/tree/c32ec60ea26d19b53437c354c1252acc3ceaa76b), `Third.affine_bound` | Third/Proof |
| Cited | Majority limit, conjectures and prior results | Gopi, Conjecture 3, Proposition 5 and Theorem 13. O'Donnell, Conjecture 5.3 and Theorem 5.18. Benjamini–Kalai–Schramm, Remark 3.7. Shmalo, Theorem 1.1. Liew and Schlesinger for the formal majority limit. The individual attributions in §1 follow the cited works | Bibliographic statements |
| Cited | Prior strict weight bound, regular estimates and the question of the largest constant | P4, Theorem 1.1 and §11. P2, Theorem 1.3. `Regular.regular_halfspaces_3000` | W/Final, R/ZMain |
| Cited | Prior upper interval and regular class in §1, §2 and README | [N](https://github.com/ShrishPremkrishna/halfspace-noise-stability/tree/fc1d8cf31119dade6875449fc20848c3ebf56053), Theorems 1.1 and 1.2, `Halfspace.Noise.noise_near_one` and `Halfspace.Noise.regular_noise` in the original noise library | Cited results, not imported in the proof |

## Attribution in Section 1

| Relation | Claim | Declaration | File or citation |
|---|---|---|---|
| Cited | Finite comparison fails for every odd dimension ≥ 5 at small positive correlation. Refined comparison, examples and correlation ranges | BKS Remark 3.7, Gopi pp. 16–17, Theorem 11 and Conjecture 3, Jain, Biswas and Sarkar, Kamath–Kumar–Manurangsi Conjecture 1 and Theorems 4, 9–10 | §1 bibliography |
| Cited | Change probability near one, leading constant and error | BKS Theorem 1.8 and Question 3.1, Peres, Shmalo Theorem 1.1 | §1 bibliography |
| Cited | Prior first-level and regular bounds and conjecture history | O’Donnell Conjecture 5.3 and Theorem 5.16, Gopi §3.4, Gotsman–Linial, De–Diakonikolas–Servedio, Fang–Wang, Eriksson, nakanoh, Matulef–O’Donnell–Rubinfeld–Servedio, P1–P4 | §1 bibliography |
| Cited | Two-direction tests, slice and matching estimates, trigonometric tools and sorted searches | P4 §§2–9 and the sources named in the final paragraph of §1 | §1 bibliography |

## Section 2

| Relation | Claim | Declaration | File |
|---|---|---|---|
| Equal | [eq:first] Singleton lower bound, r ≥ 0, arbitrary vector | `Gap.stab_ge` | NearZero |
| Equal | [lem:asin] Lemma 2.1, 0 < r ≤ 1/2 | `Gap.arcsin_le` | NearZero |
| Equal | [lem:lift] Lemma 2.2, gap hypothesis at δ/√(1+δ²), strict affine form | `Gap.lift_ge` | NearZero |
| Cited | Compact input at R = 1/2 | `Regular.Noise.regular_noise_compact`, `Regular.Noise.CompactGoal` and `Regular.Noise.Wins` | N/AssembleCompact, N/Defs. N, Theorem 1.3(ii) |
| Cited | Shift with arbitrarily small tolerance, odd lift, stability identity and inequality | `Regular.Noise.threshold_shift`, `Regular.Noise.lift_sign`, `Regular.Noise.stab_lift`, `Regular.Noise.stab_lift_le` | N/KernelThreshold, N/KernelLift. Gopi, Proposition 12 for the comparison |
| Equal | [eq:r] Choice min(1/2, √(c/2)), given the compact and gap bounds with δ,c > 0 | `Gap.interval_value`. The application to the specific inputs is also in `Gap.near_zero` | Final, NearZero |
| Equal | [cor:middle] Corollary 2.3, conditional on both endpoint intervals and the regular comparison, including the non-strict failure hypothesis and exclusion of the closed central interval. README open range | `Joint.verifiedRemaining`, `HalfspaceGap.remaining`, `Joint.verifiedNearHalf` | JointCheck, Final |

## Section 3

| Relation | Claim | Declaration | File |
|---|---|---|---|
| Cited | [eq:score] Contact cap and its perpendicular error, parity, ratio, flat clause and table | `T.Near`, `T.Listed`, `T.cap_iff_error`, `T.cap_iff_score`, `T.upperContacts`, `T.Table.milli` | W/Contact, W/Geometry, W/SelContacts, W/TwoContacts. P4, Table 1 and (2.3) |
| Equal | [lem:selection] Lemma 3.1, strict cutoff κ+10⁻¹⁰β for unit a with every entry below .80 in magnitude | `Gap.selects`, `G.Selects`, `G.Sel.selects_perm`, `G.Sel.selects_signs` | Main, Select, SelectJoin |
| Equal | [eq:A] Rounded small-region budget, .037κ, .00169, .000001, 2.75 and residual 10⁻¹⁰ | `Gap.origin_room`, `G.Sel.small_cost`, `G.Sel.select_of_near`, `G.Sel.small_nonneg`, `G.small_upperContacts` | Final, Select, SelectJoin. W/SelSmallCost and W/SelGainFull. P4, Proposition 6.2 and §7 |
| Equal | [eq:B] Strict integer inequality, 10⁻⁷ budget and 10⁻⁹ extra credit, bounds on the excess | `G.Sel.Middle.credit_box`, `G.Sel.Middle.credit_mesh`, `G.Sel.Middle.budget_credit`, `G.Sel.Middle.scalar_certified`, `G.Sel.select_of_excess`, `G.Sel.Path.select_of_potential`, `G.Sel.Path.Certified.selects` | Select. P4, Propositions 8.1–8.2. Credit and excess as in W/SelFloor before division by κ |
| Cited | Joining the 176 boxes, fourth-moment split | `T.Sel.Middle.grid_checked`, `G.Sel.Path.middle_of_potentials`, `G.Sel.Middle.Grid.middle` | W/SelGridReplay, SelectJoin. Count from P4, Table 7 |
| Equal | [eq:C] Cosine test, .797887 before allowance and .797885 after, strict comparison with κ+10⁻¹⁰ | `Gap.tree_value`, `Gap.tree_room`, `G.Trees.passes_sound`, `G.Trees.verify_safe` | W/TreeMinorant, Final, Select. P4, Propositions 9.1–9.2 |
| Equal | Closed roots with and without fourth-moment cutoff | `G.Trees.selects_of_root`, `G.high_upperContacts`, `G.concentrated_upperContacts` | SelectJoin |

## Section 4

| Relation | Claim | Declaration | File |
|---|---|---|---|
| Equal | [eq:test] Switch estimate for ρ ≤ R₀ ≤ t with the sufficient condition involving b,c | P4, Half.Switch. `T.Safe`, `T.switch_point`, `T.switch_test`, `T.safe_self`, `H.G.test_le` | W/Switch, W/Projection. The null direction uses the separate test below |
| Equal | [lem:room] Lemma 4.1, exact half-difference witness | `Gap.room_value`, `T.room` | Final, Rate |
| Equal | [lem:mixed] Lemma 4.2, one c before q, ℓ > 0 and even m ≥ 2 | `Gap.weights_two`, `T.Uniform`, `T.gap_spec`, `G.MixedAt`, `T.pack`, `T.uniform`, `G.MixedAt.mono` | Mixed, Rate |
| Equal | [eq:mixed] Strict scalar test for radial, null and tilted directions | `G.mixed_radial_at`, `T.null_switch_L`, `G.mixed_null`, `T.Tilt.test_L`, `T.Tilt.oriented_L`, `G.Tilt.mixed_tilt` | Mixed. The bound on the square of the null ratio is ρ in the file and λ in the paper. The tilt checks use .85 and .5267. Splits at 0 or .65 in W/FourLightWin, W/ExtraTilt and W/TwoTilt |
| Equal | Mixed coverage for m = 2, one heavy entry, four ones and the interior split at two heavy entries | `G.Table.profiles`, `G.Table.extras`, `G.Table.interior`, `G.Form.upper_win`, `G.Form.finite_win`, `G.Form.pair_far`, `G.Form.pair_near` | Mixed. Original cases in W/LightWin, TwoContacts, ExtraOne, ExtraThree, ExtraTilt, MatrixTest, MatrixRat, MatrixFinite, MatrixTwo and TwoTilt. P4, §4 and Proposition 4.2 |
| Equal | [eq:bj] Five flat test lengths, odd block and mixed choice, truncated subtraction of counts | `T.radii`, `T.flatRoom`, `T.oddRoom`, `T.gap`, `T.mixedRoom`, `T.room1` | Rate. `H.Y.pn` in W/Slices |
| Equal | [eq:rate] Minimum through the natural floor, cap 10⁻¹⁶/max(1,d)² | `T.rate`, `G.Stable` | Rate |
| Equal | [lem:rate] Lemma 4.3, positivity, monotonicity and size | `T.room1_pos`, `T.rate_pos`, `T.rate_anti`, `T.rate_small`, `T.rate_le` | Rate |
| Equal | [eq:level] Integer upper level and .63662 | `T.level_le`, `T.level_lt` | Rate |
| Equal | [lem:smallblocks] Lemma 4.4, flat blocks, finite two-weight rows and mass ≥162 | `G.flat_stable`, `G.Table.finite`, `G.Table.large`, `G.Table.maximum_two` | Blocks, Contacts. `G.Table.profiles` in Mixed supplies the profile hypothesis |
| Equal | Flat deficits, pair test and joint test | `Gap.Halfspace.Y.deficit_of_failure`, `Gap.Halfspace.G.flat_deficit`, `Gap.Halfspace.G.four_case714`, `Gap.Halfspace.G.sorted_flat`, `G.flat_cap` | Blocks. P4, Lemmas 3.1–3.2 and §3.1 |
| Equal | Pure twos, sorting, signed blocks, uniformity at the cap | `T.rate_flat`, `T.rate_odd`, `T.rate_mixed`, `G.pure_twos`, `G.sorted_two`, `G.of_cap`, `G.reduce_two_at` | Rate, Blocks |

## Section 5

| Relation | Claim | Declaration | File |
|---|---|---|---|
| Equal | [lem:radial] Lemma 5.1, including Y ≤ 0 for a strict block and the zero perturbation | `J.at_center`, `J.radial`, `J.of_drift` | Stable |
| Equal | Normalization by √(πd/2), unconditioned mass on ties | `T.Test.normFactor`, `T.Test.tied` | W/TestLight |
| Equal | [lem:target] [eq:target] Lemma 5.2, integer block of positive mass, t ≥ .1, square surplus | `J.one_le_mass`, `J.target_upper` | Stable |
| Equal | Single frequency with .496, sparse no-tie with mass at least 400, odd pair with mass at least 800 and constants .85 and .61225 | `J.uniform_test`, `J.SparseData.few_strict`, `J.OddPair.switch` | Stable. P4, Proposition 5.3, rows 1–6. The bounds are uniform in the direction. W/TestTwoLift, OddPair.lift transfers the merged absolute moment |
| Equal | Two-frequency slope and comparison at intermediate ratios | `J.middle_test` | Stable. The displayed rounded estimate uses the formal 1.16 and .00005. P4, §5.4, (5.20)–(5.21) for the underlying argument |
| Equal | Scalar comparison with computed mean and probability | `J.Full.shift_stable` | Stable. P4, §5.6 |
| Equal | [eq:light] [eq:low] Higher target on light directions, low-support implication and combined test | `J.LightBounds`, `J.LowData.light_bounds`, `J.low_of_failure`, `J.mixed_low`, `T.Test.Low` | Stable, W/TestLight, W/TestLowData, W/TestLowBounds (low_mean, low_mass, low_drift), W/TestCentralDrift (driftCost), W/TestDriftPoint (cubicResidual). P4, §5.5 |
| Weaker | Integer direct test, auxiliary sum and drift-only test | `J.threshold` (private), `J.Valid`, `J.valid`, `J.stable`, `J.stable_of_charge`, `J.stable_of_rows`, `J.mix_threshold_row`, `J.checked_mix`, `J.checked_custom`, `J.stable_drift` | Stable and Contacts, with W/TestGuard and W/ListAuxCheck |
| Equal | Pair merge and transfer | `J.stable_off_direction`, `J.stable_pair`, `J.pair_cmp` (private), `J.checked_pair` | Stable |
| Equal | [lem:light] [eq:exact] Lemma 5.3 at general positive denominator T | `J.target` (private), applied by `J.light_valid` | Stable. The local letter q abbreviates 10m+7(y−v) |
| Equal | [eq:pi] Rounding the mean, lower bound .875d, contribution 3.5·10⁻¹⁶d | `J.lower'` (private), `Gap.rounding_room`, `Gap.scaled_mean`, `H.szarek`, `J.light_valid` | Stable, Final, W/Szarek, W/TestLightGuard |
| Equal | Events with L ≤ .63662 | `G.Event.Plan.checked`, `G.Event.Plan.stable_ordered`, `G.Event.row`, `J.eventRows` | Events and Contacts. Count 29 from P4, Table 5 |
| Equal | [lem:contacts] Lemma 5.4, strict unit input and any listed contact | `Gap.win_near`, `G.Near.win`, `J.Full.stable_listed`, `J.Full.replays`, `J.listComplete` | Contacts. Induction and case routing from W/FullBlocks. P4, Propositions 5.3 and 5.4 |
| Equal | Reflection, scaling and the all-even cases | `J.reflect_stable`, `J.stable_scale`, `J.stable_half`, `J.halve_contact`, `J.triple_pair` | Stable. The (3,3,2) block is row 13 of contacts3_000 in W/SelContacts and uses .drift 1206045379 in W/ListFile000 via W/ListBatch |

## Section 6

| Relation | Claim | Declaration | File |
|---|---|---|---|
| Equal | [lem:mass] Lemma 6.1, 5072 for every entry | `Gap.milli_le`, `Gap.mass_le` | Main |
| Equal | [eq:c] Gap witness for every positive ε | `Gap.gapValue`, `Gap.gap_value`, `Gap.main`. Uses `H.W_ge_abs` and `H.abs_le_first` | Final, Main, W/Directions, W/Szarek |
| Equal | [eq:uniformc] Stability witness at 10⁻⁹ and 10⁻⁷ | `Gap.stability_value`, `Gap.sum_four_le`, `Gap.stability`, `Regular.regular_halfspaces_explicit` | Final, Stability, R/XMain |
| Equal | Dependence of the constants, choice before the free dimension, compact theorem at 1/2 | `T.Uniform`, `T.gap`, `T.mixedRoom`, `Gap.gapValue`, `Gap.interval_value`, `Gap.near_zero` | Rate, Final, NearZero |

## Section 7

All files here other than the cited inputs are in [Near](lean/Near).

| Relation | Claim | Declaration | File |
|---|---|---|---|
| Equal | Unit normal, singleton projection for fixed tie sign, first moment at least each magnitude, β ≤ 1 and case h² > 4/5 | `Near.singleton_gain`, `Near.score_gain`, `Near.abs_score`, `Near.dominant`, `Near.fourth_le`, `Near.surplus` | Surplus, Good |
| Cited | Sparse law, zero sign on sparse ties, squared distance and 1/3 at one half | `Near.P`, `Third.val`, `Third.sparse`, `Third.with_residual`, `Third.gaussian` | Law, Third/Kernel, Third/Proof and the one-half paper |
| Equal | [eq:rows] Vectors and weights as in the one-half paper, ordered pairs, distinct tensor indices, weight 2 and the two projected coefficients | `Near.key_inj`, `Near.key_X`, `Near.key_Z`, `Near.key_w`, `Near.extract`, `Third.with_residual` | Mixed, Third/Kernel (X, Z and w), Third/Tensor (coord and residual), Third/Proof |
| Equal | Row projection with factor −8, including equality in the tail cutoff | `Near.v`, `Near.mixed`, `Near.pair_all`, `Near.project`, `Near.moment`, `Near.truncAbs` | Mixed, Moment |
| Equal | Fourth sum on good indices at least β/3 when h² ≤ 4/5, largest bad entry, L < 5d²/4 and L ≤ 2(1−L) | `Near.smaller`, `Near.good`, `Near.good_share` | Moment, Good |
| Equal | One entry or first crossing, second and fourth moments, band polynomial and probability ≥ 1/8 | `Near.moments`, `Near.band_minor`, `Near.small_block`, `Near.large_block`, `Near.first_crossing`, `Near.choose_block` | Block |
| Equal | Difference of two biased sums, 13/50, 37/50, at most 33/d cells and probability ≥ d/64 | `Near.coin`, `Near.Y`, `Near.difference`, `Near.count_cells`, `Near.cell_cover`, `Near.cell_pair`, `Near.collision` | Collision |
| Equal | [eq:moment] Opposite signs, independence on disjoint sets, d²/16384 including d = 0 | `Near.R_flip`, `Near.R_split`, `Near.opposite_signs`, `Near.moment_lb` | Law, Moment |
| Equal | Good row fourth power divided by 17179869184 and total margin β/51539607552 | `Near.mixed_row`, `Near.mixed_gain`, `Near.surplus`, `Near.strict_surplus` | Mixed, Good, Surplus |
| Equal | [eq:reg] Unit strict comparison on [2/5,3/5] for h ≤ 10⁻⁴³, derivative and replacement constants, 10⁻⁸ gain and 7·10⁻⁹ loss coefficients | `Near.jets`, `Near.heat_bound`, `Near.regular_lower` | Jets, Regular with the compact argument of N |
| Cited | Noise kernel, symmetry, stability square, smooth sign integral | `Regular.Noise.kernel`, `Regular.Noise.T`, `Regular.Noise.T_adj`, `Regular.Noise.stab_sq`, `Regular.Q1`, `Regular.Noise.H` | N/Kernel, R/QFun, N/GaussSpec |
| Equal | I, cube generator, symmetry, positivity, evolution, spatial and time formulas for J | `Near.window`, `Near.window_sq`, `Near.N`, `Near.N_adj`, `Near.N_positive`, `Near.T_flow`, `Near.H_eq`, `Near.J_spatial`, `Near.H_time` | Frequency, Edges, Gaussian |
| Equal | [eq:force] Edge expansion, size 100√β, cubic coefficient 2/3, remainder 800β, product Lipschitz bound 356 and mean bound 1200β | `Near.force_sum`, `Near.force_size`, `Near.force_cubic`, `Near.Z_Lip`, `Near.force_mean` | Force, Skew |
| Weaker | Derivatives through orders 3, 5 and 7 bounded by 16, 100 and 1200 on I | `Near.density_jet`, `Near.jet3`, `Near.jet5`, `Near.jet7` | CompactJet, which allows the entire interval [0,3/4] |
| Equal | E, A, error equation, size bounds, square completion and differential inequalities | `Near.err_deriv`, `Near.err_size`, `Near.force_bound`, `Near.force_cross`, `Near.quotient_ineq`, `Near.energy_bound` | Force, Energy, Edges |
| Equal | Quotient derivative ≥ −2, thresholds 10000, 9999 and 19000, log bound and energy through 18/25 | `Near.increment`, `Near.log_upper`, `Near.frequency_bound`, `Near.err_energy` | Frequency, Force |
| Equal | Conditional interpolation, its derivative and endpoint formulas | `Regular.Noise.mix`, `Regular.Noise.mix_deriv`, `Regular.Noise.heat`, `Near.mix_at_one`, `Near.transfer` | N/ResampleMix, N/ResampleHeat, Transport. The zero endpoint is mix_zero_deriv in N/ResampleMix |
| Weaker | Z average 268β, signed flip bound, derivative and skew errors 132000β and 224000β, tᵏ ≥ 1/8 for k ≤ 5, transfer 360000β for orders 0 and 2 | `Regular.Noise.chow_dist_sq`, `Near.Z_sgn`, `Near.Z_test`, `Near.mix_point`, `Near.mix_skew`, `Near.mix_signed`, `Near.transfer` | N/RotateChow, Skew, Transport. Transfer also allows order 1 |
| Equal | Stein estimates on the product and the signed test after linear subtraction, 1280000β and 11000β | `Regular.Noise.chow_mean`, `Near.compare_test`, `Near.prod_test`, `Near.rem_test`, `Near.signed_value`, `Near.smooth_value` | N/Rotate, Comparison, Tests, Pairing |
| Cited | Gaussian values at order zero | `Regular.Noise.sign_arcsin`, `Regular.Noise.gauss_norm` | N/GaussConvolution and N/GaussNorm |
| Weaker | Gaussian values at order two, factors −t⁴ and −t⁶ | `Near.gauss_product`, `Near.gauss_signed`, `Near.Q_sq_d` | Gaussian, signed formula specialized at r = t² |
| Equal | [eq:pairs] Mixed and smooth values, size E and both J comparisons | `Near.mixed_est`, `Near.mixed_value`, `Near.smooth_value`, `Near.size_bound`, `Near.mixed_J`, `Near.smooth_J` | Pairing |
| Equal | [eq:diff] Derivative in t, energy identity, bounds 10002, 22·10⁹, 30006 and 66·10⁹ for β ≥ 10⁻¹⁷² and 2/3 ≤ t ≤ 18/25 | `Near.gapCurve`, `Near.gap_deriv`, `Near.energy_split`, `Near.energy_close`, `Near.gap_deriv_bound` | GapDerivative, Pairing. The formula for G′ is in Variation |
| Equal | Radius 10⁻²², square-root interval and distance, maximum argument and split at β = 10⁻¹⁷² | `Near.range_of_near`, `Near.root_window`, `Near.root_distance`, `Near.interior_bound`, `Near.near_unit` | Interval |
| Equal | Positivity, positive scaling, threshold shift and strict lift with arbitrary weights | `Near.near_strict`, `Near.near_affine`, `Regular.Noise.threshold_shift`, `Regular.Noise.stab_lift_le` | Interval, N/KernelThreshold, N/KernelLift |

## Section 8

Here E denotes Regular.Noise.Every. Files are in [Every](lean/Every) unless specified otherwise. The threshold row has no ties. Its remaining coefficients need no normalization.

| Relation | Claim | Declaration | File |
|---|---|---|---|
| Equal | [thm:mass] Theorem 1.6, abstract and README, strict homogeneous sign, 19 times the total squared norm at most 29 times one squared coefficient, closed interval | `Joint.dominant`, `Joint.allCorrelations`, `Joint.verifiedMass`, `E.mass` | JointStatement, JointCheck, Mass |
| Equal | Strict comparison on the open interval under the same hypothesis, including equality in the coefficient test | `Joint.interior`, `Joint.verifiedInterior`, `E.mass_strict` | JointStatement, JointCheck, Mass |
| Equal | Both conclusions for a function with an odd lift admitting such a representation | `Joint.liftedDominant`, `Joint.verifiedLift`, `E.mass_lift`, `Regular.Noise.stab_lift_le` | JointStatement, JointCheck, Mass, N/KernelLift |
| Equal | Permutation, row with no ties, s² ≥ 1.9m, recovery of the strict homogeneous sign | `E.stab_perm`, `E.strict_perm`, `E.mass_head`, `E.mass_row`, `Regular.Noise.lift_sign` | Permute, Mass, N/KernelLift |
| Equal | Odd part, d, v and w, singleton equality, 0 ≤ v ≤ d | `E.oddPart`, `E.energy`, `E.first`, `E.middle`, `E.first_nn`, `E.coeff_odd_single`, `E.first_le` | Row, Quadratic, Triangle, Influence |
| Equal | [eq:liftband] Multipliers r and r³, two lower bounds for the lift including the odd-degree difference | `E.lifted_band`, `E.lift_gain`, `Regular.Noise.stab_lift` | Sharpen, Row, N/KernelLift |
| Weaker | Even part, pointwise inequalities, projection on P, mean and v bounds specialized at 1.9, including zero tail | `E.row_cases`, `E.row_bounds`, `E.row_ratio` | Score |
| Weaker | Centered square projected onto degrees two and three, squared covariance at most 2m²w, w ≥ .9²d²/2 including zero tail | `E.band_projection`, `E.band_bound`, `E.covariance_bound`, `E.outside_sq`, `E.middle_ratio` | Quadratic, ratio parameter specialized to .9 |
| Weaker | [eq:ratio] Lower bound using levels zero through three | `E.ratio_bound`, `E.mass_row` | Sharpen at .9, Mass |
| Equal | Chord in r² through 1/2, derivative comparison, endpoint squares in d and strictness | `E.slope_diff`, `E.slope_chord`, `E.arc_scale`, `E.arc_chord`, `E.nineteen_low` | Chord, Sharpen |
| Cited | Independent mask, disagreement identity of Peres (2.5) and (2.8) in the form used by N, sparse absolute first moment integral and singleton test | `Regular.Noise.maskWeight`, `Regular.Noise.meanSign`, `Regular.Noise.end_disagreement`, `Regular.Noise.sparse_moment`, `Regular.Noise.maskDir_test` | N/EndSpec, N/EndFlip, N/EndLoss, N/NearWalsh |
| Weaker | Factor comparison for 0 ≤ p ≤ 1/3, trigonometric inequality, Gaussian product and first-level contribution for p = q² ≤ 1/4 | `E.factor_slope`, `E.sparse_factor`, `E.sparse_majorant`, `E.sparse_upper`, `E.singleton_bound`, `E.proj_test` | Sparse, Residual |
| Weaker | [eq:gram] Tensor entries, column probabilities, pair signs, ternary square at most 1/3 and binary square at 2p, used for 0 < p < 1/4 | `E.weights`, `E.binary`, `E.ternary`, `E.law`, `E.edges`, `E.edge_mean`, `E.sparse_triangle`, `E.gram_stab`, `E.mean_pair`, `E.mixed_odd`, `E.gram_cs` | Gram, Residual, Triangle, Third/Triangle. The Gram estimate allows 0 ≤ p ≤ 1/2 |
| Weaker | [eq:residual] Subtraction of b times the linear projection, singleton and higher odd multipliers, bound on the loss for 0 < q < 1/2 | `E.first_resid`, `E.energy_resid`, `E.coeff_odd_even`, `E.odd_stability`, `E.arbitrary_test`, `E.residual_bounds` | Residual, Triangle. The last estimate includes q = 1/2 |
| Equal | Two Gaussian upper bounds, derivative comparison on [.41,.5], .6366, .736 and .16 | `E.arc_cubic`, `E.arc_high`, `E.upper`, `E.const_pi`, `E.slope_panel`, `E.arc_end` | Arc, BiasScalar, BiasPanels |
| Equal | d ≤ 1/2, b = .50, .35, .15, tangents .5643 and .5774 and splits at .30, .41, .435 and .455 | `E.tangents`, `E.bias_tangent`, `E.bias_left`, `E.bias_0`, `E.bias_1`, `E.bias_2`, `E.bias_q` | BiasScalar, Influence, BiasPanels |
| Equal | b = 0 on [.455,.5), square completion, strict polynomial comparison | `E.unrestricted`, `E.bias_end`, `E.bias_short` | BiasScalar, BiasPanels, Influence |
| Weaker | d ≥ 1/2, .2 ≤ q < .5, lower bound using .725 and .10125 | `E.nineteen_medium` | Sharpen, also valid at q = .5 |
| Weaker | 0 < q ≤ .2, b = .8, bounds .53, .119, .581, .54 and .5838 | `E.nineteen_high`, `E.small_q` | Sharpen, does not require the additional lower bound on d |
| Equal | Endpoints 0 and 1 for the strict homogeneous representation | `E.endpoints`, `E.mass` | Permute, Mass |

## Section 9 and checking the work

| Relation | Claim | Declaration | File |
|---|---|---|---|
| Equal | Extending the radius to 1/2 fails, and arbitrary Boolean signs fail by parity | `Joint.verifiedEndpoint`, `Joint.verifiedParity`, `IntervalChallenge.endpoint`, `IntervalChallenge.parity`, `Third.stability_parity` | JointCheck, IntervalControls, Controls |
| Equal | Twelve checked statements, including the conditional corollary | All twelve `#print axioms` commands in JointCheck. The separate statements use `Joint` definitions over Mathlib alone | JointStatement, JointCheck, JointTargets.txt |

The proof translation is implemented in [Copy](lean/Gap/Copy.lean). The build, licenses and authorship notices in the README and the verification section report the procedure and provenance. No optimal constant or additional interval is claimed.

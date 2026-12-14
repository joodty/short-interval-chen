# Lean 模块索引

[使用说明](FORMALIZATION.md) · [导入关系、声明与 SHA-256](modules.json)

每个模块名均有前缀 `ShortIntervalChen`，下表省略该前缀。示例名称按源文件提取，包含局部辅助声明，使用时注意命名空间和可见性。

## v1.2.0 新增工具（27）

[本轮综述](PULSE.zh.md) · [技术说明](README.technical.md) · [编译记录](verification/pulse.txt)

| 源码 | 部分声明 |
|---|---|
| [HourPairsScale](lean/ShortIntervalChenHourPairsScale.lean) | `local_count` · `global_count` · `low_point` · `low_moment` |
| [PulseAugment](lean/ShortIntervalChenPulseAugment.lean) | `wt` · `other` · `release` · `move` |
| [PulseCeiling](lean/ShortIntervalChenPulseCeiling.lean) | `direct` · `reflected` · `legacy` · `price` |
| [PulseCut](lean/ShortIntervalChenPulseCut.lean) | `cut` · `fit_three` · `shrink` |
| [PulseFold](lean/ShortIntervalChenPulseFold.lean) | `supported` · `multiples` · `pair` · `factors` |
| [PulseHBcover](lean/ShortIntervalChenPulseHBcover.lean) | `mode1` · `released` · `twice` · `spectralRange` |
| [PulseHecke](lean/ShortIntervalChenPulseHecke.lean) | `grouped` · `productBound` · `cost` · `sparse` |
| [PulseMeanBridge](lean/ShortIntervalChenPulseMeanBridge.lean) | `rows` · `mean_of_rows` · `mean_183` · `mean_200` |
| [PulsePack](lean/ShortIntervalChenPulsePack.lean) | `zone` · `bound` · `reach` · `pack` |
| [PulsePhase](lean/ShortIntervalChenPulsePhase.lean) | `pole` · `split` · `combine` |
| [PulsePrimitive](lean/ShortIntervalChenPulsePrimitive.lean) | `period_bound` · `complete` · `four` |
| [PulseRatio](lean/ShortIntervalChenPulseRatio.lean) | `one` · `all` · `cancellation` · `period` |
| [PulseReflectionDual](lean/ShortIntervalChenPulseReflectionDual.lean) | `low_reflect` · `low_direct` · `absorb` · `example_reflection` |
| [PulseReflectionHB](lean/ShortIntervalChenPulseReflectionHB.lean) | `sixth` · `first` · `zeroth` · `select_price` |
| [PulseReflectionKuz](lean/ShortIntervalChenPulseReflectionKuz.lean) | `compare` · `saved` · `balanced` · `comparison` |
| [PulseReflectionLift](lean/ShortIntervalChenPulseReflectionLift.lean) | `common` · `shift` · `simultaneous` · `difference` |
| [PulseReflectionLocal](lean/ShortIntervalChenPulseReflectionLocal.lean) | `linear` · `centered` · `ramanujan` · `shared` |
| [PulseReflectionMix](lean/ShortIntervalChenPulseReflectionMix.lean) | `cap` · `selected` · `checked` · `mix_count` |
| [PulseReflectionScale](lean/ShortIntervalChenPulseReflectionScale.lean) | `two` · `balanced` · `unbalanced` · `obstruction` |
| [PulseReflectionSplit](lean/ShortIntervalChenPulseReflectionSplit.lean) | `one_full` · `both_full` · `price_upper` · `uniform_barrier` |
| [PulseReflectionTriple](lean/ShortIntervalChenPulseReflectionTriple.lean) | `sufficient` · `width` · `three` · `at_target` |
| [PulseReflectionWindow](lean/ShortIntervalChenPulseReflectionWindow.lean) | `triple` · `discard` · `short_prefix` · `duplicate` |
| [PulseSelect](lean/ShortIntervalChenPulseSelect.lean) | `envelope` · `pick` |
| [PulseShear](lean/ShortIntervalChenPulseShear.lean) | `tau_pos` · `extend_prod` · `diminishing` · `fourth` |
| [PulseSieve](lean/ShortIntervalChenPulseSieve.lean) | `cap_nonneg` · `multiplicity` · `collect` · `inflated` |
| [PulseSupply](lean/ShortIntervalChenPulseSupply.lean) | `dense` · `fill` · `larger` |
| [PulseTransfer](lean/ShortIntervalChenPulseTransfer.lean) | `transfer` |

## v1.1.0 新增工具（35）

| 源码 | 部分声明 |
|---|---|
| [Aster915Switch](lean/ShortIntervalChenAster915Switch.lean) | `short` · `long` |
| [AsterBlockMargins](lean/ShortIntervalChenAsterBlockMargins.lean) | `moving_end` · `origin_three` · `moving_lengths` |
| [AsterBlocks](lean/ShortIntervalChenAsterBlocks.lean) | `selectPool` · `chooseHigh` · `parts` |
| [AsterBlocksCover](lean/ShortIntervalChenAsterBlocksCover.lean) | `origin_actual` · `moving_actual` |
| [AsterBothMoment](lean/ShortIntervalChenAsterBothMoment.lean) | `with_loss` · `combine` · `margins` |
| [AsterBothPressure](lean/ShortIntervalChenAsterBothPressure.lean) | `collision_energy` · `pressure` · `count` |
| [AsterConductor](lean/ShortIntervalChenAsterConductor.lean) | `conductor_count` · `conductor_sum` |
| [AsterCone](lean/ShortIntervalChenAsterCone.lean) | `range_one` · `range_two` · `ceiling` |
| [AsterCorrelation](lean/ShortIntervalChenAsterCorrelation.lean) | `correlation_energy` · `correlation_sieve` |
| [AsterDense](lean/ShortIntervalChenAsterDense.lean) | `origin_three` · `dense_small` · `dense_large` |
| [AsterDirected](lean/ShortIntervalChenAsterDirected.lean) | `directed` |
| [AsterDual](lean/ShortIntervalChenAsterDual.lean) | `pair` · `small_pair` · `tilt_gap` |
| [AsterFamilies](lean/ShortIntervalChenAsterFamilies.lean) | `near` · `far` |
| [AsterFreeSplit](lean/ShortIntervalChenAsterFreeSplit.lean) | `trichotomy` |
| [AsterGreedy](lean/ShortIntervalChenAsterGreedy.lean) | `divisors` |
| [AsterHeath](lean/ShortIntervalChenAsterHeath.lean) | `algebra` · `fifth` · `fifth_sum` |
| [AsterHessian](lean/ShortIntervalChenAsterHessian.lean) | `stationary` · `gain` · `examples` |
| [AsterKlThree](lean/ShortIntervalChenAsterKlThree.lean) | `seed_corr` · `step_twice` · `center3_corr` |
| [AsterLadder](lean/ShortIntervalChenAsterLadder.lean) | `reach` · `actual_factor` |
| [AsterLocal](lean/ShortIntervalChenAsterLocal.lean) | `punctured` · `coeff_units` · `coeff_nonzero` |
| [AsterMovingFactors](lean/ShortIntervalChenAsterMovingFactors.lean) | `choose_short` · `shift_margin` · `five_cover` |
| [AsterMovingFour](lean/ShortIntervalChenAsterMovingFour.lean) | `four_cover` · `small_band_four` · `large_band_four` |
| [AsterMovingPhase](lean/ShortIntervalChenAsterMovingPhase.lean) | `small_band` · `large_band` |
| [AsterMovingSplit](lean/ShortIntervalChenAsterMovingSplit.lean) | `add_small` · `three_large` · `trichotomy` |
| [AsterMovingTriple](lean/ShortIntervalChenAsterMovingTriple.lean) | `three_step_3` · `three_cover` · `three_moving` |
| [AsterPeel](lean/ShortIntervalChenAsterPeel.lean) | `subset_window` · `peel` |
| [AsterPole](lean/ShortIntervalChenAsterPole.lean) | `small_support` · `constant_of_period` · `survives` |
| [AsterPrices](lean/ShortIntervalChenAsterPrices.lean) | `triple_bound` · `direct_bound` · `direct_origin` |
| [AsterPrincipalLog](lean/ShortIntervalChenAsterPrincipalLog.lean) | `lower_log` · `upper_log` · `base_bound` |
| [AsterRatioCount](lean/ShortIntervalChenAsterRatioCount.lean) | `oriented` · `multiplicity` |
| [AsterRatioSquare](lean/ShortIntervalChenAsterRatioSquare.lean) | `expansion` · `square` |
| [AsterTrichotomy](lean/ShortIntervalChenAsterTrichotomy.lean) | `add_small` · `three_large` · `trichotomy` |
| [AsterTriple](lean/ShortIntervalChenAsterTriple.lean) | `all_type_two` · `all_type_three` · `price_mono` |
| [AsterUnitary](lean/ShortIntervalChenAsterUnitary.lean) | `unit_orth` · `correlation_step` |
| [AsterWindow](lean/ShortIntervalChenAsterWindow.lean) | `moving` · `counterexample_family` · `marker_gap` |

## 四点相关与整除（7）

| 源码 | 部分声明 |
|---|---|
| [PrismCycle](lean/ShortIntervalChenPrismCycle.lean) | `cycles` · `cycle_payment` · `cycle_bound` |
| [PrismDet](lean/ShortIntervalChenPrismDet.lean) | `collision_moduli` · `collision_pair_unique` · `prime_collision_bound` |
| [PrismDetBase](lean/ShortIntervalChenPrismDetBase.lean) | `det` · `collision_swap` · `collision_bound_of_pairs` |
| [PrismMinor](lean/ShortIntervalChenPrismMinor.lean) | `minor_identity` · `same_row_dvd` · `same_column_dvd` |
| [PrismPack](lean/ShortIntervalChenPrismPack.lean) | `pack` · `pack_disjoint` · `pack_card` |
| [PrismRecipBase](lean/ShortIntervalChenPrismRecipBase.lean) | `ph` · `invPh` |
| [PrismTools](lean/ShortIntervalChenPrismTools.lean) | `square_linear` · `cycle_diagonal` · `cycle_charge` |

## 单位群与分布估计（29）

| 源码 | 部分声明 |
|---|---|
| [AqAnalyticCaps](lean/ShortIntervalChenAqAnalyticCaps.lean) | `Corner` · `frozen_moving` · `frozen_even_sqrt` |
| [AqAnalyticHits](lean/ShortIntervalChenAqAnalyticHits.lean) | `cardinal_one_class` · `hits` · `weighted_hits` |
| [AqAnalyticLayer](lean/ShortIntervalChenAqAnalyticLayer.lean) | `positive_part` · `unweight` |
| [AqAnalyticRestrict](lean/ShortIntervalChenAqAnalyticRestrict.lean) | `unit_mu` · `scaled_row` · `restricted` |
| [AqAnalyticSawBase](lean/ShortIntervalChenAqAnalyticSawBase.lean) | `e` |
| [AqAnalyticSawFreq](lean/ShortIntervalChenAqAnalyticSawFreq.lean) | `freq` · `pair_freq` · `insert_zero` |
| [AqAnalyticSawGrouped](lean/ShortIntervalChenAqAnalyticSawGrouped.lean) | `bin` · `grouped` · `grouped_initial` |
| [AqAnalyticSawLog](lean/ShortIntervalChenAqAnalyticSawLog.lean) | `width_log` · `squared_error` |
| [AqAnalyticSawScale](lean/ShortIntervalChenAqAnalyticSawScale.lean) | `choose_groups` · `normalize` · `scaled` |
| [AqAnalyticUnitBase](lean/ShortIntervalChenAqAnalyticUnitBase.lean) | `row` · `vm` |
| [AqAnalyticUnitCRT](lean/ShortIntervalChenAqAnalyticUnitCRT.lean) | `repr` · `combined` · `alone` |
| [AqAnalyticUnitCancel](lean/ShortIntervalChenAqAnalyticUnitCancel.lean) | `high_vanish` · `high_cancel` · `both_cancel` |
| [AqAnalyticUnitCorrelate](lean/ShortIntervalChenAqAnalyticUnitCorrelate.lean) | `joint` · `algebra` · `correlate` |
| [AqAnalyticUnitCounting](lean/ShortIntervalChenAqAnalyticUnitCounting.lean) | `position` · `congruences` |
| [AqAnalyticUnitDensity](lean/ShortIntervalChenAqAnalyticUnitDensity.lean) | `zeros` · `density` |
| [AqAnalyticUnitEndpoint](lean/ShortIntervalChenAqAnalyticUnitEndpoint.lean) | `floor_cast` · `oscillation` · `endpoint_error` |
| [AqAnalyticUnitFiber](lean/ShortIntervalChenAqAnalyticUnitFiber.lean) | `fibers` · `reduced` · `cardinal` |
| [AqAnalyticUnitFrame](lean/ShortIntervalChenAqAnalyticUnitFrame.lean) | `Frame` · `Frame.count` · `Frame.pair` |
| [AqAnalyticUnitHigh](lean/ShortIntervalChenAqAnalyticUnitHigh.lean) | `high` · `high_expand` |
| [AqAnalyticUnitHits](lean/ShortIntervalChenAqAnalyticUnitHits.lean) | `atom` · `exact_hit` · `shift_count` |
| [AqAnalyticUnitIncidence](lean/ShortIntervalChenAqAnalyticUnitIncidence.lean) | `incidences` |
| [AqAnalyticUnitIncomplete](lean/ShortIntervalChenAqAnalyticUnitIncomplete.lean) | `joint_shift` · `assemble` · `incomplete` |
| [AqAnalyticUnitLift](lean/ShortIntervalChenAqAnalyticUnitLift.lean) | `push` · `project` · `project_root` |
| [AqAnalyticUnitMixed](lean/ShortIntervalChenAqAnalyticUnitMixed.lean) | `mixed_count` · `unit_count` |
| [AqAnalyticUnitOrth](lean/ShortIntervalChenAqAnalyticUnitOrth.lean) | `common_div` · `subtract` · `orth` |
| [AqAnalyticUnitProgression](lean/ShortIntervalChenAqAnalyticUnitProgression.lean) | `progression` · `vanish` |
| [AqAnalyticUnitRoot](lean/ShortIntervalChenAqAnalyticUnitRoot.lean) | `root` · `compatible` · `row_unit` |
| [AqAnalyticUnitSmallTerms](lean/ShortIntervalChenAqAnalyticUnitSmallTerms.lean) | `hit` · `mixed_error` · `main_error` |
| [AqAnalyticUnitZero](lean/ShortIntervalChenAqAnalyticUnitZero.lean) | `period` |

## 标记与切换（28）

| 源码 | 部分声明 |
|---|---|
| [AqSwitchAbel](lean/ShortIntervalChenAqSwitchAbel.lean) | `mob` · `abel_factor` · `log_box_abel` |
| [AqSwitchBarrier](lean/ShortIntervalChenAqSwitchBarrier.lean) | `price` · `before_switch` · `moving_at_current_level` |
| [AqSwitchBarrierDirect](lean/ShortIntervalChenAqSwitchBarrierDirect.lean) | `upper` · `arg_logs` · `direct_le` |
| [AqSwitchBarrierLogs](lean/ShortIntervalChenAqSwitchBarrierLogs.lean) | `a` · `ratio_le` · `budget` |
| [AqSwitchBarrierTail](lean/ShortIntervalChenAqSwitchBarrierTail.lean) | `line` · `density_ge` · `tail_ge` |
| [AqSwitchBoxes](lean/ShortIntervalChenAqSwitchBoxes.lean) | `keys` · `product_mass` · `product_le` |
| [AqSwitchBridge](lean/ShortIntervalChenAqSwitchBridge.lean) | `split_batch` · `bridge_opt` · `bridge` |
| [AqSwitchCut](lean/ShortIntervalChenAqSwitchCut.lean) | `linearize` · `scaled_bound` · `cut_one` |
| [AqSwitchCutBase](lean/ShortIntervalChenAqSwitchCutBase.lean) | `cost` · `priced` · `priced_bound` |
| [AqSwitchEdge](lean/ShortIntervalChenAqSwitchEdge.lean) | `splitLog_edge` |
| [AqSwitchGeneral](lean/ShortIntervalChenAqSwitchGeneral.lean) | `packed_vm` · `general_identity` · `general_error` |
| [AqSwitchGeneralBase](lean/ShortIntervalChenAqSwitchGeneralBase.lean) | `facet` · `packed` · `pack` |
| [AqSwitchIdentity](lean/ShortIntervalChenAqSwitchIdentity.lean) | `marks` · `cutoff_lt` · `size` |
| [AqSwitchMixed](lean/ShortIntervalChenAqSwitchMixed.lean) | `hit` · `residue_mass` · `mixed_mean` |
| [AqSwitchQuantile](lean/ShortIntervalChenAqSwitchQuantile.lean) | `below` · `recover3` · `boundary` |
| [AqSwitchQuantileCost](lean/ShortIntervalChenAqSwitchQuantileCost.lean) | `required` · `single_price` · `estimate` |
| [AqSwitchRecip](lean/ShortIntervalChenAqSwitchRecip.lean) | `inv` · `inv_eq` · `inv_cast` |
| [AqSwitchRecipAnyRows](lean/ShortIntervalChenAqSwitchRecipAnyRows.lean) | `batch` · `missing` · `omitted_card` |
| [AqSwitchRecipEndpoints](lean/ShortIntervalChenAqSwitchRecipEndpoints.lean) | `shift_exists` · `floor_shift` · `endpoints` |
| [AqSwitchRecipMoebius](lean/ShortIntervalChenAqSwitchRecipMoebius.lean) | `indicator` · `phi_expansion` · `interval` |
| [AqSwitchRecipPrimeError](lean/ShortIntervalChenAqSwitchRecipPrimeError.lean) | `fract_diff` · `prime_error_sharp` · `prime_error` |
| [AqSwitchRecipPrimes](lean/ShortIntervalChenAqSwitchRecipPrimes.lean) | `primeBand` |
| [AqSwitchRecipRow](lean/ShortIntervalChenAqSwitchRecipRow.lean) | `unit_error` · `row_zero` · `row_zero_sum` |
| [AqSwitchRecipTranspose](lean/ShortIntervalChenAqSwitchRecipTranspose.lean) | `beta_one` · `segment_error` · `typeII_error` |
| [AqSwitchTripleCollapse](lean/ShortIntervalChenAqSwitchTripleCollapse.lean) | `splitLog` · `grid2` · `collapse` |
| [AqSwitchTripleGrid](lean/ShortIntervalChenAqSwitchTripleGrid.lean) | `grid_row` · `alpha_antidiagonal` · `long_one` |
| [AqSwitchTriplePair](lean/ShortIntervalChenAqSwitchTriplePair.lean) | `form` · `facets` · `split_form` |
| [AqSwitchTripleShape](lean/ShortIntervalChenAqSwitchTripleShape.lean) | `active` · `form_tri` · `typeII_tri` |

## 有限集分组与界（28）

| 源码 | 部分声明 |
|---|---|
| [AtlasAbel](lean/ShortIntervalChenAtlasAbel.lean) | `unit_e` · `lip_e` · `abel` |
| [AtlasBend](lean/ShortIntervalChenAtlasBend.lean) | `bend` · `rounded` |
| [AtlasBill](lean/ShortIntervalChenAtlasBill.lean) | `dominate` · `three` |
| [AtlasBits](lean/ShortIntervalChenAtlasBits.lean) | `bounded.bits` · `bounded.transpose` · `bounded.gt` |
| [AtlasCells](lean/ShortIntervalChenAtlasCells.lean) | `tag` · `tag_span` · `cell_cost` |
| [AtlasColor](lean/ShortIntervalChenAtlasColor.lean) | `part` · `monoLabel` · `colors` |
| [AtlasCore](lean/ShortIntervalChenAtlasCore.lean) | `thick` · `thicken` |
| [AtlasCross](lean/ShortIntervalChenAtlasCross.lean) | `rectCost.frame` · `rectCost.two` |
| [AtlasCurve](lean/ShortIntervalChenAtlasCurve.lean) | `osc` · `osc_bound` · `curvature` |
| [AtlasExtend](lean/ShortIntervalChenAtlasExtend.lean) | `saving2` · `wide_shape` · `eventual_wide` |
| [AtlasFit](lean/ShortIntervalChenAtlasFit.lean) | `Fit` · `cut` · `partition` |
| [AtlasFrame](lean/ShortIntervalChenAtlasFrame.lean) | `frame` · `bounded.restrict` · `zero` |
| [AtlasGram](lean/ShortIntervalChenAtlasGram.lean) | `pair` · `sum_diagonal` · `l1` |
| [AtlasMass](lean/ShortIntervalChenAtlasMass.lean) | `total` · `mask_empty` · `rectCost.sub` |
| [AtlasPaint](lean/ShortIntervalChenAtlasPaint.lean) | `cost_weaken` · `partition` |
| [AtlasPeel](lean/ShortIntervalChenAtlasPeel.lean) | `staircase_lt` · `staircase_gt` · `peel_gt` |
| [AtlasPower](lean/ShortIntervalChenAtlasPower.lean) | `lo` · `near_scope` · `wide_scope` |
| [AtlasPrice](lean/ShortIntervalChenAtlasPrice.lean) | `errorCost` · `price` · `rounding` |
| [AtlasRed](lean/ShortIntervalChenAtlasRed.lean) | `tintCost` · `select_color` · `red_blue` |
| [AtlasRich](lean/ShortIntervalChenAtlasRich.lean) | `Rich` · `Rich.pieces` · `curved` |
| [AtlasRichSpan](lean/ShortIntervalChenAtlasRichSpan.lean) | `slack` · `eventually_rich` |
| [AtlasRow](lean/ShortIntervalChenAtlasRow.lean) | `uniform_row` · `typeIIq` · `local_vaughan` |
| [AtlasSlow](lean/ShortIntervalChenAtlasSlow.lean) | `rem` · `slow` |
| [AtlasSpan](lean/ShortIntervalChenAtlasSpan.lean) | `eventual_fit` |
| [AtlasTensor](lean/ShortIntervalChenAtlasTensor.lean) | `MatrixR` · `bounded.match_one` · `bounded.equal` |
| [AtlasTree](lean/ShortIntervalChenAtlasTree.lean) | `staircase` |
| [AtlasUnit](lean/ShortIntervalChenAtlasUnit.lean) | `residue` · `unit_indicator` · `unit_mean` |
| [AtlasWide](lean/ShortIntervalChenAtlasWide.lean) | `Wide` · `partition` · `curvature6` |

## 端点与周期（18）

| 源码 | 部分声明 |
|---|---|
| [OrbitAbel](lean/ShortIntervalChenOrbitAbel.lean) | `layers` · `common_tail_limit` · `common_tail` |
| [OrbitAbelCRT](lean/ShortIntervalChenOrbitAbelCRT.lean) | `target_equation` · `row_empty` · `exact_range` |
| [OrbitAbelCRTCore](lean/ShortIntervalChenOrbitAbelCRTCore.lean) | `target` · `pair_iff` · `joint` |
| [OrbitAbelCRTCover](lean/ShortIntervalChenOrbitAbelCRTCover.lean) | `cover` · `amp_bound` · `mass_plain` |
| [OrbitAbelCRTDouble](lean/ShortIntervalChenOrbitAbelCRTDouble.lean) | `tone` · `full` · `phase_spectrum` |
| [OrbitAbelCRTFourier](lean/ShortIntervalChenOrbitAbelCRTFourier.lean) | `signal` · `coeff_bound` · `reconstruct` |
| [OrbitAbelCRTHalf](lean/ShortIntervalChenOrbitAbelCRTHalf.lean) | `half_mass` · `half_phase` |
| [OrbitAbelCRTMass](lean/ShortIntervalChenOrbitAbelCRTMass.lean) | `signal_mass` · `trace_inj` · `mass_sub` |
| [OrbitAbelCRTMean](lean/ShortIntervalChenOrbitAbelCRTMean.lean) | `one_window` · `shift_l1` · `shift_l2` |
| [OrbitAbelCRTMixed](lean/ShortIntervalChenOrbitAbelCRTMixed.lean) | `expand_main` · `mixed` · `principal` |
| [OrbitAbelCRTPeriodic](lean/ShortIntervalChenOrbitAbelCRTPeriodic.lean) | `signal_pair` · `power_period` · `phase_period` |
| [OrbitAbelCRTShort](lean/ShortIntervalChenOrbitAbelCRTShort.lean) | `amp` · `inject_selected` · `short_mass` |
| [OrbitAbelCRTSignal](lean/ShortIntervalChenOrbitAbelCRTSignal.lean) | `total` · `exact_signal` · `exact_majorant` |
| [OrbitAbelCRTSpectrum](lean/ShortIntervalChenOrbitAbelCRTSpectrum.lean) | `active` · `signal_nat` · `row_reconstruct` |
| [OrbitAbelCRTTones](lean/ShortIntervalChenOrbitAbelCRTTones.lean) | `tone_norm` · `kernel_ratio` · `harmonic_bound` |
| [OrbitHarvest](lean/ShortIntervalChenOrbitHarvest.lean) | `bottom` · `band_sum` · `harvest` |
| [OrbitTranspose](lean/ShortIntervalChenOrbitTranspose.lean) | `row_transport` · `translated_at` · `translated` |
| [OrbitWeightMean](lean/ShortIntervalChenOrbitWeightMean.lean) | `spectrum_cast` · `coeff_mean` · `spectrum_mean` |

## 互素和与拆分（10）

| 源码 | 部分声明 |
|---|---|
| [LiftAffineCount](lean/ShortIntervalChenLiftAffineCount.lean) | `plus_one_sum` · `affine_unit_count` · `affine_count` |
| [LiftPairClean](lean/ShortIntervalChenLiftPairClean.lean) | `clean` · `removed_charge` · `clean_bound` |
| [LiftPowerSupport](lean/ShortIntervalChenLiftPowerSupport.lean) | `power_support` · `power_support_sqrt` |
| [LiftSplit](lean/ShortIntervalChenLiftSplit.lean) | `smallPart` · `split_exact` · `part_bounds` |
| [LiftSplitCount](lean/ShortIntervalChenLiftSplitCount.lean) | `properSet` · `bad_union` · `bad_count` |
| [LiftSplitMass](lean/ShortIntervalChenLiftSplitMass.lean) | `properLoad` · `properLoad_sum` · `properLoad_fiber` |
| [LiftSplitPower](lean/ShortIntervalChenLiftSplitPower.lean) | `onlyPrime` · `exceptional` · `power_exceptional` |
| [LiftSplitSum](lean/ShortIntervalChenLiftSplitSum.lean) | `one_power` · `power_mass` · `power_window` |
| [LiftSplitUnique](lean/ShortIntervalChenLiftSplitUnique.lean) | `large_of_product` · `onlyPrime_of_large` · `onlyPrime_fixed` |
| [LiftSquareTail](lean/ShortIntervalChenLiftSquareTail.lean) | `square_reciprocal` · `square_tail_aux` · `square_tail` |

## 二进层与频率（3）

| 源码 | 部分声明 |
|---|---|
| [FluxDyad](lean/ShortIntervalChenFluxDyad.lean) | `dyadLimit` · `dyad_log` · `dyad_est` |
| [FluxDyadBase](lean/ShortIntervalChenFluxDyadBase.lean) | `bucketSize` · `lane` · `lane_size` |
| [FluxSparseGcd](lean/ShortIntervalChenFluxSparseGcd.lean) | `rough` · `rough_card_sharp` · `rough_card` |

## 矩形估计与求积（28）

| 源码 | 部分声明 |
|---|---|
| [NovaCenterResidues](lean/ShortIntervalChenNovaCenterResidues.lean) | `bad` · `union_bound` · `bad_cover` |
| [NovaFineHarmonic](lean/ShortIntervalChenNovaFineHarmonic.lean) | `ticket` · `increment` · `row_integral` |
| [NovaFinePoly](lean/ShortIntervalChenNovaFinePoly.lean) | `series` · `ceiling` · `sum_row` |
| [NovaFineTable](lean/ShortIntervalChenNovaFineTable.lean) | `marks` · `total72` · `table_exact` |
| [NovaHalfHarmonic](lean/ShortIntervalChenNovaHalfHarmonic.lean) | `ticket` · `increment` · `row_integral` |
| [NovaHalfPoly](lean/ShortIntervalChenNovaHalfPoly.lean) | `series` · `log_cap` · `ceiling` |
| [NovaHalfTable](lean/ShortIntervalChenNovaHalfTable.lean) | `poly` · `total70` · `table_exact` |
| [NovaNear](lean/ShortIntervalChenNovaNear.lean) | `near` · `side` · `single` |
| [NovaNearPair](lean/ShortIntervalChenNovaNearPair.lean) | `num` · `side_pair` · `pair` |
| [NovaNearUnion](lean/ShortIntervalChenNovaNearUnion.lean) | `pair_union` · `pairBad` · `union_bound` |
| [NovaPrimeBandNear](lean/ShortIntervalChenNovaPrimeBandNear.lean) | `near` · `fixed_card` · `near_card` |
| [NovaProgression](lean/ShortIntervalChenNovaProgression.lean) | `translate` · `count_err` · `progression_err` |
| [NovaRectCS](lean/ShortIntervalChenNovaRectCS.lean) | `matSum` · `first` · `fourth` |
| [NovaRectOrbit](lean/ShortIntervalChenNovaRectOrbit.lean) | `full` · `clean_abs_orbits` · `clean_le_orbits` |
| [NovaRectPrune](lean/ShortIntervalChenNovaRectPrune.lean) | `clean` · `collision_distinct` · `collision_card` |
| [NovaRectShared](lean/ShortIntervalChenNovaRectShared.lean) | `shared` · `shared_count_core` · `shared_count` |
| [NovaRectSplit](lean/ShortIntervalChenNovaRectSplit.lean) | `diag` · `trace4_split` · `trace4_le` |
| [NovaSeparated](lean/ShortIntervalChenNovaSeparated.lean) | `dvd_prod_gcd` · `zero_of_small` · `zero_of_small_G` |
| [NovaSix](lean/ShortIntervalChenNovaSix.lean) | `P` · `action_trace` · `sixth` |
| [NovaSixCenter](lean/ShortIntervalChenNovaSixCenter.lean) | `center` · `regular_of_square` · `P_square` |
| [NovaSixTrace](lean/ShortIntervalChenNovaSixTrace.lean) | `trace6` · `trace6_regular` · `trace6_square` |
| [NovaTable](lean/ShortIntervalChenNovaTable.lean) | `bits` · `sumStep5` · `table_exact` |
| [NovaVaughan](lean/ShortIntervalChenNovaVaughan.lean) | `short` · `decompose` · `decompose_of_le` |
| [NovaVaughanSuffix](lean/ShortIntervalChenNovaVaughanSuffix.lean) | `increment` · `typeI_bound` · `typeI_reduction` |
| [NovaWaveCartesian](lean/ShortIntervalChenNovaWaveCartesian.lean) | `grid` · `pair_le` · `all_slices` |
| [NovaWideHarmonic](lean/ShortIntervalChenNovaWideHarmonic.lean) | `ticket` · `row_ticket_zero` · `row_integral` |
| [NovaWidePoly](lean/ShortIntervalChenNovaWidePoly.lean) | `series` · `log_cap` · `ceiling` |
| [NovaWideTable](lean/ShortIntervalChenNovaWideTable.lean) | `poly` · `total70` · `table_exact` |

## 弱对偶与对数（3）

| 源码 | 部分声明 |
|---|---|
| [LPDual](lean/ShortIntervalChenLPDual.lean) | `price` · `origin` · `moving` |
| [LPLog](lean/ShortIntervalChenLPLog.lean) | `averaged` · `first_opt` · `first` |
| [LPLogBase](lean/ShortIntervalChenLPLogBase.lean) | `coeff` · `expand` · `split_box` |

## 其他算术与数值工具（19）

| 源码 | 部分声明 |
|---|---|
| [970Constants](lean/ShortIntervalChen970Constants.lean) | `lowerCoefficient` · `mark_bound` · `coefficient_margin` |
| [970Quadrature](lean/ShortIntervalChen970Quadrature.lean) | `bits` · `table_exact` · `ticket_ceiling` |
| [ActualQuarterScales](lean/ShortIntervalChenActualQuarterScales.lean) | `fifth_width` · `locally_separated` · `scales` |
| [DecQuadFineTable](lean/ShortIntervalChenDecQuadFineTable.lean) | `block90` · `block176` · `table_exact` |
| [DecQuadFineTableMiddle](lean/ShortIntervalChenDecQuadFineTableMiddle.lean) | `block40` · `block89` · `table_middle` |
| [DecQuadFineTablePrefix](lean/ShortIntervalChenDecQuadFineTablePrefix.lean) | `bits` · `block39` · `table_prefix` |
| [DecQuadTable](lean/ShortIntervalChenDecQuadTable.lean) | `bits` · `block53` · `table_exact` |
| [DivisorRetention](lean/ShortIntervalChenDivisorRetention.lean) | `mass` · `first_moment` · `retained` |
| [ElementaryOmega](lean/ShortIntervalChenElementaryOmega.lean) | `weight_any_power` |
| [HalfMark](lean/ShortIntervalChenHalfMark.lean) | `score` · `list_bound` · `factor_bound` |
| [HalfQuadrature](lean/ShortIntervalChenHalfQuadrature.lean) | `bits` · `ticket_ceiling` · `coefficient_margin` |
| [MacroIntegral](lean/ShortIntervalChenMacroIntegral.lean) | `lengthJ` · `strip_integral` · `mesh_integral_upper` |
| [MacroQuadrature](lean/ShortIntervalChenMacroQuadrature.lean) | `ticket` · `log_budget` · `table_margin` |
| [PanGeometry](lean/ShortIntervalChenPanGeometry.lean) | `productLo` · `endpoint_log_bounds` · `endpoint_errors_absorb` |
| [PrimePowerBand](lean/ShortIntervalChenPrimePowerBand.lean) | `powers` · `cover` · `tail` |
| [RelativeSaving](lean/ShortIntervalChenRelativeSaving.lean) | `absorb` |
| [ThinCost](lean/ShortIntervalChenThinCost.lean) | `sqrt_add_le` · `cost` |
| [ThinSaving](lean/ShortIntervalChenThinSaving.lean) | `scale` · `power_scale` · `receipt_scale` |
| [UnitParseval](lean/ShortIntervalChenUnitParseval.lean) | `coeff` · `energy` · `coefficient_L1` |

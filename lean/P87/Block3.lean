import P87.Natural

set_option maxRecDepth 30000
set_option maxHeartbeats 100000000

theorem P87.block3_checked : P87.runBlock 3 = true := by decide +kernel

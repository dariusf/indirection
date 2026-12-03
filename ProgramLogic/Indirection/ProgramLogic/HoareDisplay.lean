import Indirection.ProgramLogic.Hoare
import Indirection.ProgramLogic.GoalDisplay

declare_goal_display Indirection.Wp.hoare where
  PRE := P
  POST := Q
  MASK := E hide Top.top
  CODE := e

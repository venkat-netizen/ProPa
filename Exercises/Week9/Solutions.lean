import Testing.Assert
import Std.Data.HashMap.Basic

/-
In the following exercises, we want to model a simplified HTTP server.
The focus is on the usage of monad transformers.

The server should accept code submissions from students for multiple assignments.
These submissions will then be retrived and graded by teachers.
-/

-- A form sent in a request.
abbrev Form := Std.HashMap String String

-- A simplified HTTP POST request.
structure Request where
  path: String
  form: Form
deriving Repr

/-
Extract the value of `key` in `form`.
Return an error message if no value exists for the key.
-/
def Form.field (key: String) (form: Form) : Except String String :=
  -- SOLUTION
  match form[key]? with
  | some field => return field
  | none => throw s!"Field {key} missing"
  -- END

-- Extract a type out of a form.
class FromForm (T: Type) where
  extract: Form -> Except String T

abbrev Username := String

-- The extracted form for the `/get-submission` path.
structure GetSubmissionForm where
  username: Username
  password: String
  assignmentName: String
  studentName: Username

-- Use `Form.field` to extract all fields.
instance : FromForm GetSubmissionForm where
  extract form := do
    -- SOLUTION
    let username <- form.field "username"
    let password <- form.field "password"
    let assignmentName <- form.field "assignmentName"
    let studentName <- form.field "studentName"
    return { username, password, assignmentName, studentName }
    -- END

inductive Grade where
| VeryGood
| Good
| Ok
| Bad
| VeryBad
deriving Repr

-- The extracted form for the `/grade` path. `super` is used to avoid duplication.
structure GradeForm where
  super: GetSubmissionForm
  grade: Grade

/-
Use `FromForm` to extract `super` and `Form.field` to extract the grade as a string first.
Then, parse the grade as `Grade` and return an error message if the parsing fails.
-/
instance : FromForm GradeForm where
  extract form := do
    -- SOLUTION
    let super <- FromForm.extract form
    let gradeStr <- form.field "grade"
    let grade <- match gradeStr with
                 | "VeryGood" => pure Grade.VeryGood
                 | "Good" => pure Grade.Good
                 | "Ok" => pure Grade.Ok
                 | "Bad" => pure Grade.Bad
                 | "VeryBad" => pure Grade.VeryBad
                 | _ => throw s!"Can't parse {gradeStr} as grade"
    return { super, grade }
    -- END

-- The extracted form for the `/submit` path. `code` is the submission in form of source code.
structure SubmitForm where
  username: Username
  password: String
  assignmentName: String
  code: String

-- Use `Form.field` to extract all fields.
instance : FromForm SubmitForm where
  extract form := do
    -- SOLUTION
    let username <- form.field "username"
    let password <- form.field "password"
    let assignmentName <- form.field "assignmentName"
    let code <- form.field "code"
    return { username, password, assignmentName, code }
    -- END

inductive HttpStatus where
| Ok
| BadRequest
| Unauthorized
| NotFound
deriving Repr

structure Response where
  status: HttpStatus
  body: String
deriving Repr

inductive Role where
| Student
| Teacher
deriving Repr, BEq

instance : ToString Role where
  toString role := match role with
                   | Role.Student => "Student"
                   | Role.Teacher => "Teacher"

structure User where
  password: String
  role: Role
deriving Repr

structure Submission where
  code: String
  grade: Option Grade
deriving Repr

abbrev Submissions := Std.HashMap Username Submission
abbrev AssignmentName := String

structure ServerState where
  users: Std.HashMap Username User
  assignments: Std.HashMap AssignmentName Submissions
deriving Repr

/-
The combined monad to be used for the rest of the exercises.
The error type for `Except` is `Response` although handlers later will return `M Response`.
This means that practically both the `ok` and `error` variants are of type `Response`.
The advantage of this approach is that we can use `throw` for an early abort.
-/
abbrev M := StateT ServerState (ExceptT Response IO)

/-
Check that there is a user in `ServerState.users` with `username`. In that case, compare the
password and role of that user with the input `password` and `role`. If any of them doesn't match
or the user doesn't exist, log the event using `IO.println`. Then, throw `Unauthorized` with an
error message.
-/
def checkUser (username: Username) (password: String) (role: Role) : M Unit := do
  -- SOLUTION
  let st <- get
  if st.users[username]? >>= (fun user => user.password == password && user.role == role) != some true then
    IO.println s!"Tried to log in as {role} with {username} and {password}"
    throw { status := HttpStatus.Unauthorized, body := "Incorrect username, password or required role" }
  -- END

/-
Handler for the `/get-submissions` path.
1. Use `checkUser` with the `Teacher` role.
2. Look for the submission with `studentName` in the assignment with `assignmentName`.
  - If the submission exists, return `Ok` with the submission's `code`.
  - Otherwise, throw `NotFound` with an error message.
-/
def getSubmission (form: GetSubmissionForm) : M Response := do
  -- SOLUTION
  checkUser form.username form.password Role.Teacher
  let st <- get
  match st.assignments[form.assignmentName]? >>= (fun assignment => assignment[form.studentName]?) with
  | some submission => return { status := HttpStatus.Ok, body := submission.code }
  | none => throw { status := HttpStatus.NotFound, body := "Submission not found" }
  -- END

/-
Handler for the `/grade` path.
1. Use `checkUser` with the `Teacher` role.
2. Look for the submission with `studentName` in the assignment with `assignmentName`.
  - If the submission exists, set its grade, update the state and return `Ok` with a success message.
  - Otherwise, throw `BadRequest` with an error message.
-/
def grade (form: GradeForm) : M Response := do
  -- SOLUTION
  checkUser form.super.username form.super.password Role.Teacher
  let st <- get
  match st.assignments[form.super.assignmentName]? with
  | none => throw { status := HttpStatus.BadRequest, body := s!"No assignment {form.super.assignmentName}" }
  | some assignment =>
    match assignment[form.super.studentName]? with
    | none => throw { status := HttpStatus.BadRequest, body := s!"No submission from the student {form.super.studentName}" }
    | some submission => 
      let assignment := assignment.insert form.super.studentName { submission with grade := form.grade }
      set { st with assignments := st.assignments.insert form.super.assignmentName assignment }
      return { status := HttpStatus.Ok, body := "Grade successfully set" }
  -- END

/-
Handler for the `/submit` path.
1. Use `checkUser` with the `Student` role.
2. Look for the submission with `username` in the assignment with `assignmentName`.
  - If the assignment doesn't exist, throw `BadRequest` with an error message.
  - If the submission already exists and has a grade, throw `BadRequest` with an error message.
  - Otherwise, insert the submission or update its `code`, update the state and return `Ok` with a
    success message.
-/
def submit (form: SubmitForm) : M Response := do
  -- SOLUTION
  checkUser form.username form.password Role.Student
  let st <- get
  match st.assignments[form.assignmentName]? with
  | none => throw { status := HttpStatus.BadRequest, body := s!"No assignment {form.assignmentName}" }
  | some assignment =>
    if (assignment[form.username]? >>= Submission.grade).isSome then
      throw { status := HttpStatus.BadRequest, body := "There is already a submission with a grade" }
    let assignment := assignment.insert form.username { code := form.code, grade := none }
    set { st with assignments := st.assignments.insert form.assignmentName assignment }
    return { status := HttpStatus.Ok, body := "Successful submission" }
  -- END

/-
Use `FromForm` to extract the form that the `handler` expects as its only argument.
- If the extraction succeeds, call the handler.
- Otherwise, throw `BadRequest` with an error message.
-/
def withForm [FromForm T] (form: Form) (handler: T -> M Response) : M Response :=
  -- SOLUTION
  match FromForm.extract form with
  | Except.ok form => handler form
  | Except.error e => throw { status := HttpStatus.BadRequest, body := s!"Invalid form: {e}" }
  -- END

def router (request: Request) : M Response := do
  IO.println s!"Request: {repr request}"
  match request with
  | ⟨"/get-submission", form⟩ => withForm form getSubmission
  | ⟨"/grade", form⟩ => withForm form grade
  | ⟨"/submit", form⟩ => withForm form submit
  | _ => throw { status := HttpStatus.NotFound, body := "Not found" }

#eval router {
  path := "/submit",
  form := Std.HashMap.emptyWithCapacity
    |>.insert "username" "max"
    |>.insert "password" "123"
    |>.insert "assignmentName" "a"
    |>.insert "code" "1 + 1"
  } |>.run {
    users := Std.HashMap.emptyWithCapacity
      |>.insert "max" { password := "123", role := Role.Student }
      |>.insert "lea" { password := "456", role := Role.Teacher },
    assignments := Std.HashMap.emptyWithCapacity
  } |>.run

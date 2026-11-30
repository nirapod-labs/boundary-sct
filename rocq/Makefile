COQC ?= coqc
JASMIN ?= $(error set JASMIN to the proofs directory of the Jasmin tree, e.g. make JASMIN=/path/to/jasmin/proofs)

FLAGS = -R . BoundarySCT
JFLAGS = -w -notation-overridden,-ambiguous-paths \
  -R $(JASMIN)/3rdparty Jasmin -R $(JASMIN)/arch Jasmin -R $(JASMIN)/compiler Jasmin \
  -R $(JASMIN)/lang Jasmin -R $(JASMIN)/ssrmisc Jasmin -R $(JASMIN)/itrees Jasmin

MODEL = Boundary Example BoundaryRSB ExampleRSB Unwinding Machine \
  Concrete FenceNeeded DepthNeeded DepthNeededLr ClearingNeeded TailCall
JAS = JasminEmbed PostLink Checker EndToEnd Discharge ZeroWindow RaRun ArmFrame \
  InstancesX86 InstancesArm MultiExport InstancesMultiX86 InstancesMultiArm InstanceX86 \
  InstanceX86Clear

all: model jasmin assumptions

model: $(MODEL:=.vo)

jasmin: $(JAS:=.vo)

assumptions: Assumptions.v AssumptionsMulti.v model jasmin
	$(COQC) $(JFLAGS) $(FLAGS) Assumptions.v
	$(COQC) $(JFLAGS) $(FLAGS) AssumptionsMulti.v

$(MODEL:=.vo): %.vo: %.v
	$(COQC) $(FLAGS) $<

$(JAS:=.vo): %.vo: %.v
	$(COQC) $(JFLAGS) $(FLAGS) $<

Example.vo: Boundary.vo
BoundaryRSB.vo: Boundary.vo
ExampleRSB.vo: Boundary.vo BoundaryRSB.vo
Unwinding.vo: Boundary.vo BoundaryRSB.vo
Machine.vo: Boundary.vo
Concrete.vo: Boundary.vo Machine.vo
FenceNeeded.vo DepthNeeded.vo DepthNeededLr.vo ClearingNeeded.vo: Boundary.vo Machine.vo \
  Concrete.vo
TailCall.vo: Boundary.vo Machine.vo Concrete.vo FenceNeeded.vo

JasminEmbed.vo: Boundary.vo Machine.vo
PostLink.vo: JasminEmbed.vo Machine.vo Unwinding.vo Boundary.vo
Checker.vo: JasminEmbed.vo Machine.vo Boundary.vo
EndToEnd.vo: Checker.vo PostLink.vo JasminEmbed.vo Machine.vo Unwinding.vo Boundary.vo
Discharge.vo: EndToEnd.vo
ZeroWindow.vo: Discharge.vo Checker.vo PostLink.vo
RaRun.vo: Checker.vo PostLink.vo
ArmFrame.vo: RaRun.vo ZeroWindow.vo Discharge.vo EndToEnd.vo
InstancesX86.vo: RaRun.vo Discharge.vo EndToEnd.vo
InstanceX86.vo: InstancesX86.vo RaRun.vo Discharge.vo EndToEnd.vo
InstanceX86Clear.vo: InstanceX86.vo
InstancesArm.vo: ArmFrame.vo Discharge.vo EndToEnd.vo
MultiExport.vo: EndToEnd.vo Discharge.vo Checker.vo PostLink.vo
InstancesMultiX86.vo: MultiExport.vo InstancesX86.vo RaRun.vo
InstancesMultiArm.vo: MultiExport.vo ArmFrame.vo RaRun.vo

clean:
	rm -f *.vo *.vok *.vos *.glob .*.aux .lia.cache

.PHONY: all model jasmin assumptions clean

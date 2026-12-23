import Basis.Verwijzing
import Wetgeving.Rijk.RVV1990.H01.Begrippen
import Wetgeving.Rijk.RegelingGeluidproduktieSportmotoren.H01.Grenswaarden

/-!
# Besluit geluidproduktie sportmotoren (art. 1–5)

Bron: BWBR0007578, toestand 1 januari 2024 (`BWBR0007578_2024-01-01_0.xml` uit de
BWB-repository), geldend op de peildatum 9 februari 2024.
<https://wetten.overheid.nl/BWBR0007578/2024-02-09>

APV 5:32 lid 3 laat het verbod op crosswedstrijden en -ritten wijken voor situaties waarin dit
besluit voorziet. **Interpretatie:** het besluit voorziet in elk *gebruik* van een sportmotor: art. 2
bepaalt dan of het mag (geluidsniveau en terrein). Voor andere voertuigen, en voor het enkel
aanwezig hebben van een sportmotor, voorziet het niet.
-/

namespace Wetgeving.BesluitGeluidproduktieSportmotoren

open Wetgeving.RegelingGeluidproduktieSportmotoren (Wedstrijdsoort art1_overschrijdt)

/-- Een voertuig, met de kenmerken van art. 1. -/
structure Voertuig where
  rvv : RVV1990.Voertuig
  /-- Onder a: voorzien van een kenteken als bedoeld in art. 36 Wvw 1994. -/
  kenteken : Bool
  /-- Onder b: bestemd of gebruikt voor de beoefening van de motorsport. -/
  motorsport : Bool
  deriving DecidableEq, Repr

/-- Art. 1: "sportmotor: motorrijtuig op minder dan vier wielen, a. dat niet voorzien is van een
kenteken […] en b. dat bestemd is of gebruikt wordt voor de beoefening van de motorsport".
"Motorrijtuig" is het begrip van art. 1 lid 1 onder c Wvw 1994; het besluit definieert het niet. -/
@[artikel "1"]
def art1_sportmotor (v : Voertuig) : Bool :=
  Wegenverkeerswet1994.art1_lid1_c_motorrijtuig v.rvv.wvw && decide (v.rvv.wvw.wielen < 4) &&
    !v.kenteken && v.motorsport

/-- Een crossauto of quad heeft vier wielen en is dus geen sportmotor. -/
theorem art1_vierWielen (v : Voertuig) (h : 4 ≤ v.rvv.wvw.wielen) : art1_sportmotor v = false := by
  simp [art1_sportmotor, Nat.not_lt.mpr h]

/-- Feiten over het voertuig en de rit. -/
structure Feiten where
  voertuig : Voertuig
  /-- Het voertuig wordt gebruikt (bereden), niet alleen aanwezig gehouden. -/
  gebruik : Bool
  /-- Waarvoor de sportmotor bedoeld is, voor de grenswaarde. -/
  soort : Wedstrijdsoort := .cross
  /-- Gemeten geluiddrukniveau in dB(A), volgens de voorgeschreven methode. -/
  gemeten : Nat := 0
  /-- Art. 2 onder b: op een terrein als bedoeld in art. 3.304 Bal waarvoor het bevoegd gezag de
  omgevingsvergunning van art. 3.305 Bal heeft verleend. -/
  vergundTerrein : Bool := false
  /-- Art. 3 lid 1: ontheffing van onder a, door het bevoegd gezag, voor een evenement op zo'n
  terrein. -/
  ontheffingGeluid : Bool := false
  /-- Art. 3 lid 2: ontheffing van onder b, door gedeputeerde staten, voor een evenement. -/
  ontheffingTerrein : Bool := false
  deriving DecidableEq, Repr

/-- Art. 2 onder a met art. 3 lid 1 en art. 4: te veel geluid, zonder ontheffing. De ontheffing
bestaat alleen voor een evenement op een vergund terrein. -/
@[artikel "2"]
def art2_a_overtreding (f : Feiten) : Bool :=
  art1_sportmotor f.voertuig && f.gebruik && art1_overschrijdt f.soort f.gemeten &&
    !(f.ontheffingGeluid && f.vergundTerrein)

/-- Art. 2 onder b met art. 3 lid 2: gebruik buiten een vergund terrein, zonder ontheffing. -/
@[artikel "2"]
def art2_b_overtreding (f : Feiten) : Bool :=
  art1_sportmotor f.voertuig && f.gebruik && !f.vergundTerrein && !f.ontheffingTerrein

/-- Art. 2: het is verboden de sportmotor zo te gebruiken. Art. 5 (overgangsrecht voor typen van
vóór 1 mei 1996) is sinds 1 mei 1997 uitgewerkt. -/
@[artikel "2"]
def art2_verboden (f : Feiten) : Bool := art2_a_overtreding f || art2_b_overtreding f

/-- Koppelpunt voor APV 5:32 lid 3: het besluit voorziet in het gebruik van een sportmotor. -/
@[artikel "2"]
def art2_voorziet (f : Feiten) : Bool := art1_sportmotor f.voertuig && f.gebruik

/-- Wat art. 2 verbiedt, is altijd een situatie waarin het besluit voorziet. -/
theorem art2_verboden_voorziet (f : Feiten) (h : art2_verboden f = true) :
    art2_voorziet f = true := by
  simp only [art2_verboden, art2_a_overtreding, art2_b_overtreding, Bool.or_eq_true,
    Bool.and_eq_true] at h
  simp only [art2_voorziet, Bool.and_eq_true]
  rcases h with h | h
  · exact h.1.1
  · exact h.1.1

/-- Een ontheffing van gedeputeerde staten buiten een vergund terrein helpt niet tegen te veel
geluid: de geluidsontheffing van lid 1 geldt alleen op een vergund terrein. -/
theorem art3_geluidBuitenTerrein (f : Feiten) (ht : f.vergundTerrein = false)
    (hs : art2_voorziet f = true) (hg : art1_overschrijdt f.soort f.gemeten = true) :
    art2_a_overtreding f = true := by
  simp only [art2_voorziet, Bool.and_eq_true] at hs
  simp [art2_a_overtreding, hs.1, hs.2, ht, hg]

/-- Een crossmotor zonder kenteken. -/
def voorbeeldCrossmotor : Voertuig :=
  { rvv := { wvw := { motor := some (.verbranding true 250 30000), wielen := 2,
                      constructiesnelheid := 120 } },
    kenteken := false, motorsport := true }

/-- Crossen op een willekeurig weiland is verboden door dit besluit; APV 5:32 wijkt dan. -/
example : let f : Feiten := { voertuig := voorbeeldCrossmotor, gebruik := true, gemeten := 95 }
    art2_verboden f = true ∧ art2_voorziet f = true := by decide

/-- Een crossmotor met kenteken valt buiten het besluit: daar houdt APV 5:32 betekenis. -/
example : art2_voorziet
    { voertuig := { voorbeeldCrossmotor with kenteken := true }, gebruik := true } = false := by decide

end Wetgeving.BesluitGeluidproduktieSportmotoren

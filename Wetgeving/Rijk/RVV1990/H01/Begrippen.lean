import Basis.Verwijzing
import Wetgeving.Rijk.Wegenverkeerswet1994.H01.Begrippen

/-!
# RVV 1990, hoofdstuk I: begripsbepalingen (art. 1)

Bron: BWBR0004825, toestand 1 juli 2023 (`BWBR0004825_2023-07-01_0.xml` uit de
BWB-repository), geldend op de peildatum 9 februari 2024. De volgende toestand begint op
1 juli 2024. <https://wetten.overheid.nl/BWBR0004825/2024-02-09>

De APV gebruikt uit art. 1: **voertuigen**, **motorvoertuigen** en **parkeren** (APV 1:1, en
daarmee 4:6b, 4:7, 4:13 en hoofdstuk 5), **vrachtauto** (4:6c, 5:8a) en **rijbaan** (5:10).

Het RVV berust op de Wegenverkeerswet 1994, dus de definities van art. 1 lid 1 Wvw gelden hier
ook (aanhef van dat lid). Daar komen "bromfiets" en "fiets met trapondersteuning" vandaan.
Een RVV-voertuig is daarom een Wvw-voertuig met de kenmerken die alleen het RVV nodig heeft.

Twee definities verwijzen naar elkaar: een gehandicaptenvoertuig is "geen bromfiets" (RVV),
een bromfiets is "niet zijnde een gehandicaptenvoertuig" (Wvw). We lossen dat op door eerst
de kenmerken van een gehandicaptenvoertuig te toetsen, daarmee de Wvw-bromfiets te bepalen en
daarna het gehandicaptenvoertuig. `art1_gehandicaptenvoertuig_vastPunt` bewijst dat de uitkomst
aan beide definities tegelijk voldoet.
-/

namespace Wetgeving.RVV1990

open Wetgeving.Wegenverkeerswet1994 (art1_lid1_e_bromfiets art1_lid1_ea_fietsMetTrapondersteuning
  art1_lid1_c_motorrijtuig)

/-- Kenmerken van een voertuig voor art. 1 RVV 1990. Maten: breedte in cm, massa in kg. -/
structure Voertuig where
  /-- De kenmerken uit art. 1 lid 1 Wvw 1994 (motor, wielen, snelheid, fiets, …). -/
  wvw : Wegenverkeerswet1994.Voertuig := {}
  /-- Het voertuig is een tram. Een trein op eigen baan is geen RVV-voertuig. -/
  tram : Bool := false
  /-- Een bespannen of onbespannen wagen (ook een kruiwagen, kinderwagen of bolderkar). -/
  wagen : Bool := false
  /-- Ingericht voor het vervoer van een gehandicapte. -/
  ingerichtVoorGehandicapte : Bool := false
  breedte : Nat := 0
  /-- Ingericht voor het vervoer van personen (vrachtauto). -/
  ingerichtVoorPersonenvervoer : Bool := false
  /-- Bestemd voor het vervoer van goederen (bestelauto). -/
  bestemdVoorGoederenvervoer : Bool := false
  /-- Toegestane maximum massa (kg). -/
  toegestaneMaximumMassa : Nat := 0
  deriving DecidableEq, Repr

/-- "Gemotoriseerd": voortbewogen door een motor op het voertuig of door tractie van elders. -/
def Voertuig.gemotoriseerd (v : Voertuig) : Bool :=
  v.wvw.motor.isSome || v.wvw.tractieVanElders

/-- De kenmerken van een gehandicaptenvoertuig, behalve "en geen bromfiets is": ingericht voor
het vervoer van een gehandicapte, niet breder dan 1,10 meter en zonder motor of met een motor
met een door de constructie bepaalde maximumsnelheid van ten hoogste 45 km/h. -/
@[artikel "1"]
def art1_gehandicaptenvoertuigKenmerken (v : Voertuig) : Bool :=
  v.ingerichtVoorGehandicapte && decide (v.breedte ≤ 110) &&
    (v.wvw.motor.isNone || decide (v.wvw.constructiesnelheid ≤ 45))

/-- Bromfiets: art. 1 lid 1 onder e Wvw 1994, met de gehandicaptenkenmerken van art. 1 RVV. -/
@[artikel "1"]
def art1_bromfiets (v : Voertuig) : Bool :=
  art1_lid1_e_bromfiets (art1_gehandicaptenvoertuigKenmerken v) v.wvw

/-- Art. 1, "gehandicaptenvoertuig: voertuig dat is ingericht voor het vervoer van een
gehandicapte, niet breder is dan 1,10 meter en niet is uitgerust met een motor, dan wel is
uitgerust met een motor waarvan de door de constructie bepaalde maximumsnelheid niet meer dan
45 km per uur bedraagt, en geen bromfiets is". -/
@[artikel "1"]
def art1_gehandicaptenvoertuig (v : Voertuig) : Bool :=
  art1_gehandicaptenvoertuigKenmerken v && !art1_bromfiets v

/-- De twee definities zijn samen consistent: wie de Wvw-bromfiets bepaalt met het
RVV-gehandicaptenvoertuig als invoer, krijgt dezelfde uitkomst als `art1_bromfiets`. Een
gehandicaptenvoertuig is dus nooit een bromfiets, en omgekeerd. -/
theorem art1_gehandicaptenvoertuig_vastPunt (v : Voertuig) :
    art1_lid1_e_bromfiets (art1_gehandicaptenvoertuig v) v.wvw = art1_bromfiets v := by
  unfold art1_gehandicaptenvoertuig art1_bromfiets
  cases hk : art1_gehandicaptenvoertuigKenmerken v
  · rfl
  · have hg := Wegenverkeerswet1994.art1_lid1_e_gehandicapt v.wvw
    cases hb : v.wvw.kentekenbewijsBromfiets
    · rw [hg, hb]; simp [hg, hb]
    · rw [hg, hb]; simp [art1_lid1_e_bromfiets, hb]

/-- Een gehandicaptenvoertuig met een kentekenbewijs als bromfiets is een bromfiets: de
slotzin van art. 1 lid 1 onder e Wvw gaat voor. -/
theorem art1_gehandicapt_metBromfietskenteken (v : Voertuig)
    (hk : v.wvw.kentekenbewijsBromfiets = true) :
    art1_bromfiets v = true ∧ art1_gehandicaptenvoertuig v = false := by
  simp [art1_gehandicaptenvoertuig, art1_bromfiets, art1_lid1_e_bromfiets, hk]

/-- Art. 1, "motorvoertuigen: alle gemotoriseerde voertuigen behalve bromfietsen, fietsen met
trapondersteuning en gehandicaptenvoertuigen, bestemd om anders dan langs rails te worden
voortbewogen". -/
@[artikel "1"]
def art1_motorvoertuig (v : Voertuig) : Bool :=
  v.gemotoriseerd && !art1_bromfiets v && !art1_lid1_ea_fietsMetTrapondersteuning v.wvw &&
    !art1_gehandicaptenvoertuig v && !v.wvw.langsSpoorstaven

/-- Art. 1, "voertuigen: fietsen, bromfietsen, gehandicaptenvoertuigen, motorvoertuigen, trams
en wagens". "Gemotoriseerde voertuigen" in de definitie van motorvoertuig lezen we als
gemotoriseerde vervoermiddelen; anders verwijzen de twee definities in een kring naar elkaar. -/
@[artikel "1"]
def art1_voertuig (v : Voertuig) : Bool :=
  v.wvw.fiets || art1_bromfiets v || art1_gehandicaptenvoertuig v || art1_motorvoertuig v ||
    v.tram || v.wagen

/-- Elk motorvoertuig is een voertuig. -/
theorem art1_motorvoertuig_is_voertuig (v : Voertuig) (h : art1_motorvoertuig v = true) :
    art1_voertuig v = true := by
  simp [art1_voertuig, h]

/-- Elke bromfiets is een voertuig. -/
theorem art1_bromfiets_is_voertuig (v : Voertuig) (h : art1_bromfiets v = true) :
    art1_voertuig v = true := by
  simp [art1_voertuig, h]

/-- Een bromfiets is nooit een motorvoertuig. -/
theorem art1_bromfiets_geenMotorvoertuig (v : Voertuig) (h : art1_bromfiets v = true) :
    art1_motorvoertuig v = false := by
  simp [art1_motorvoertuig, h]

/-- Een gehandicaptenvoertuig is geen motorvoertuig en geen bromfiets. -/
theorem art1_gehandicaptenvoertuig_apart (v : Voertuig) (h : art1_gehandicaptenvoertuig v = true) :
    art1_motorvoertuig v = false ∧ art1_bromfiets v = false := by
  simp only [art1_gehandicaptenvoertuig, Bool.and_eq_true, Bool.not_eq_true'] at h
  simp [art1_motorvoertuig, h.2, art1_gehandicaptenvoertuig, h.1]

/-- Elk RVV-motorvoertuig is een motorrijtuig in de zin van art. 1 lid 1 onder c Wvw. Het
omgekeerde geldt niet: een bromfiets is een motorrijtuig maar geen motorvoertuig. -/
theorem art1_motorvoertuig_is_motorrijtuig (v : Voertuig) (h : art1_motorvoertuig v = true) :
    art1_lid1_c_motorrijtuig v.wvw = true := by
  simp only [art1_motorvoertuig, Voertuig.gemotoriseerd, Bool.and_eq_true, Bool.not_eq_true']
    at h
  simp [art1_lid1_c_motorrijtuig, h]

/-! ## Parkeren, vrachtauto, bestelauto, rijbaan -/

/-- Het laten stilstaan van een voertuig. Tijden in minuten. -/
structure Stilstand where
  voertuig : Voertuig
  duur : Nat
  /-- De tijd die nodig is voor én gebruikt wordt tot het onmiddellijk in- of uitstappen van
  passagiers of het onmiddellijk laden of lossen van goederen. -/
  nodigEnGebruiktVoorInUitstappenOfLaden : Nat
  deriving DecidableEq, Repr

/-- Art. 1, "parkeren: het laten stilstaan van een voertuig anders dan gedurende de tijd die
nodig is voor en gebruikt wordt tot het onmiddellijk in- of uitstappen van passagiers of voor
het onmiddellijk laden of lossen van goederen". -/
@[artikel "1"]
def art1_parkeren (s : Stilstand) : Bool :=
  art1_voertuig s.voertuig && decide (s.nodigEnGebruiktVoorInUitstappenOfLaden < s.duur)

/-- Art. 1, "vrachtauto: motorvoertuig, niet ingericht voor het vervoer van personen, waarvan
de toegestane maximum massa meer bedraagt dan 3500 kg". -/
@[artikel "1"]
def art1_vrachtauto (v : Voertuig) : Bool :=
  art1_motorvoertuig v && !v.ingerichtVoorPersonenvervoer && decide (3500 < v.toegestaneMaximumMassa)

/-- Art. 1, "bestelauto: motorvoertuig, bestemd voor het vervoer van goederen, waarvan de
toegestane maximum massa niet meer bedraagt dan 3500 kg". -/
@[artikel "1"]
def art1_bestelauto (v : Voertuig) : Bool :=
  art1_motorvoertuig v && v.bestemdVoorGoederenvervoer && decide (v.toegestaneMaximumMassa ≤ 3500)

/-- Een vrachtauto is nooit een bestelauto (de massagrenzen sluiten elkaar uit). -/
theorem art1_vrachtauto_geenBestelauto (v : Voertuig) (h : art1_vrachtauto v = true) :
    art1_bestelauto v = false := by
  simp only [art1_vrachtauto, Bool.and_eq_true, decide_eq_true_eq] at h
  simp [art1_bestelauto, Nat.not_le.mpr h.2]

/-- Een weggedeelte, voor de definitie van rijbaan. -/
structure Weggedeelte where
  bestemdVoorRijdendeVoertuigen : Bool
  fietspadOfFietsBromfietspad : Bool := false
  deriving DecidableEq, Repr

/-- Art. 1, "rijbaan: elk voor rijdende voertuigen bestemd weggedeelte met uitzondering van de
fietspaden en de fiets/bromfietspaden". -/
@[artikel "1"]
def art1_rijbaan (w : Weggedeelte) : Bool :=
  w.bestemdVoorRijdendeVoertuigen && !w.fietspadOfFietsBromfietspad

/-! ## Voorbeelden -/

/-- Een personenauto. -/
def voorbeeldAuto : Voertuig :=
  { wvw := Wegenverkeerswet1994.voorbeeldAuto, ingerichtVoorPersonenvervoer := true,
    toegestaneMaximumMassa := 1800 }

/-- Een benzinescooter van 50 cm³. -/
def voorbeeldScooter : Voertuig := { wvw := Wegenverkeerswet1994.voorbeeldScooter }

/-- Een gewone e-bike. -/
def voorbeeldEbike : Voertuig := { wvw := Wegenverkeerswet1994.voorbeeldEbike }

/-- Een handbewogen rolstoel van 70 cm breed. -/
def voorbeeldRolstoel : Voertuig := { ingerichtVoorGehandicapte := true, breedte := 70 }

/-- Een scootmobiel: elektromotor, 15 km/h, 65 cm breed. Zonder de uitzondering voor
gehandicaptenvoertuigen zou dit een bromfiets onder d zijn. -/
def voorbeeldScootmobiel : Voertuig :=
  { wvw := { motor := some (.elektro 500), wielen := 4, constructiesnelheid := 15 },
    ingerichtVoorGehandicapte := true, breedte := 65 }

/-- Een vrachtauto van 18 ton. -/
def voorbeeldVrachtauto : Voertuig :=
  { wvw := { motor := some (.verbranding false 7000 200000), wielen := 4,
               constructiesnelheid := 90, euTypegoedkeuringVereist := true },
    toegestaneMaximumMassa := 18000 }

/-- Een kruiwagen (een onbespannen wagen). -/
def voorbeeldKruiwagen : Voertuig := { wagen := true, wvw := { wielen := 1 } }

example : art1_motorvoertuig voorbeeldAuto = true ∧ art1_vrachtauto voorbeeldAuto = false := by
  decide
example : art1_bromfiets voorbeeldScooter = true ∧ art1_motorvoertuig voorbeeldScooter = false ∧
    art1_voertuig voorbeeldScooter = true := by
  decide
example : art1_voertuig voorbeeldEbike = true ∧ art1_motorvoertuig voorbeeldEbike = false := by
  decide
example : art1_gehandicaptenvoertuig voorbeeldRolstoel = true ∧
    art1_voertuig voorbeeldRolstoel = true := by decide
example : art1_gehandicaptenvoertuig voorbeeldScootmobiel = true ∧
    art1_bromfiets voorbeeldScootmobiel = false ∧
    art1_motorvoertuig voorbeeldScootmobiel = false := by decide
example : art1_vrachtauto voorbeeldVrachtauto = true := by decide
example : art1_voertuig voorbeeldKruiwagen = true ∧ art1_motorvoertuig voorbeeldKruiwagen = false :=
  by decide

/-- Een auto die 2 minuten stilstaat om iemand te laten uitstappen (waarvoor 2 minuten nodig
zijn) parkeert niet; na 10 minuten wel. -/
example : art1_parkeren ⟨voorbeeldAuto, 2, 2⟩ = false ∧ art1_parkeren ⟨voorbeeldAuto, 10, 2⟩ = true :=
  by decide

/-- Een rijbaan sluit fietspaden uit, ook als daar (brom)fietsen rijden. -/
example : art1_rijbaan
    { bestemdVoorRijdendeVoertuigen := true, fietspadOfFietsBromfietspad := true } = false := by
  decide

end Wetgeving.RVV1990

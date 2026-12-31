import Basis.Verwijzing
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H3.Prostitutie

/-!
# APV 3:8a lid 1 en 3:9–3:11 — Sluiting, intrekking, wijziging en verlenging

Brontekst: `bron/tekst/H3.md`. Of een ander artikel van dit hoofdstuk is overtreden, rekent dat artikel
zelf uit. 3:20 ontbreekt daarbij: dat artikel geeft een bevoegdheid en bevat geen verbod.
-/

namespace Wetgeving.APVNissewaard2020.H3

open Wetgeving.APVNissewaard2020
open Wetgeving

/-! ## APV 3:10 Melding gewijzigde omstandigheden -/

/-- APV 3:10: de vergunninghouder moet melden als het bedrijf "niet langer in overeenstemming is
met de op grond van artikel 3:8, eerste lid, in de vergunning opgenomen gegevens". -/
@[artikel "3:10"]
def art3_10_meldplichtig (v : art3_3_Vergunning) (feitelijk : art3_8_Gegevens) : Prop :=
  feitelijk ≠ v.gegevens

/-- APV 3:10: de vergunninghouder meldt zo spoedig mogelijk aan het bevoegde orgaan. -/
@[artikel "3:10"]
def art3_10_overtreding (v : art3_3_Vergunning) (feitelijk : art3_8_Gegevens)
    (zoSpoedigMogelijkAanBevoegdOrgaanGemeld : Bool) : Prop :=
  art3_10_meldplichtig v feitelijk ∧ zoSpoedigMogelijkAanBevoegdOrgaanGemeld = false

instance (v f) : Decidable (art3_10_meldplichtig v f) := by
  unfold art3_10_meldplichtig; infer_instance

instance (v f b) : Decidable (art3_10_overtreding v f b) := by
  unfold art3_10_overtreding; infer_instance

/-! ## APV 3:9 Intrekkingsgronden -/

/-- Waarvoor gevaar dreigt (voor 3:9 lid 1 onder d en lid 2 onder f). -/
inductive Gevaar where
  | openbareOrde | veiligheid | overig
  deriving DecidableEq, Repr

/-- De feiten over een prostitutiebedrijf voor 3:14, 3:15 en 3:17. -/
@[artikel "3:9"]
structure art3_9_Prostitutiefeiten where
  /-- 3:14 lid 1: de prostituees die de exploitant laat werken -/
  prostituees : List Werkzame := []
  /-- 3:15 lid 1 en 2 -/
  plan : Option art3_15_Bedrijfsplan
  /-- 3:15 lid 3: het plan is bij de aanvraag overgelegd -/
  planBijAanvraag : Bool := true
  /-- 3:15 lid 4: per voorgenomen wijziging van het plan: onverwijld gemeld -/
  planwijzigingenGemeld : List Bool := []
  /-- 3:15 lid 5: per werkzame prostituee: rechten op schrift, uitgereikt in begrijpelijke taal -/
  rechtenUitgereikt : List (Bool × Bool) := []
  /-- 3:15 lid 6: zichtbaar voor de klant, alle weigeringsrechten vermeld, aantal talen -/
  bekendmaking : Bool × Bool × Nat := (true, true, 2)
  /-- 3:17 lid 1: tijdens de uitoefening is een exploitant of beheerder aanwezig: per moment of
  de exploitant en of de beheerder er was -/
  aanwezigheid : List (Bool × Bool) := []
  /-- 3:17 lid 2 -/
  zorgplichten : art3_17_Feiten

/-- 3:15 is nageleefd, alle leden. -/
@[artikel "3:15"]
def art3_15_nageleefd (f : art3_9_Prostitutiefeiten) (a : Activiteit) (inrichting : Option Nat) :
    Bool :=
  art3_15_planVoldoet f.plan && art3_15_lid3_nageleefd a f.planBijAanvraag &&
    f.planwijzigingenGemeld.all (art3_15_lid4_meldingNageleefd true) &&
    f.rechtenUitgereikt.all (fun (opSchrift, uitgereikt) =>
      art3_15_lid5_nageleefd true opSchrift uitgereikt) &&
    art3_15_lid6_nageleefd inrichting f.bekendmaking.1 f.bekendmaking.2.1 f.bekendmaking.2.2

/-- De feiten over een uitstalling voor 3:22. -/
@[artikel "3:22"]
structure art3_22_Geval where
  zeggenschap : List (H1.Zeggenschap Nat Nat)
  zaak : Nat
  handeling : art3_22_Handeling
  inOfOpZaak : Bool
  openlijk : Bool
  erotischPornografisch : Bool
  bekendgemaakt : Option Dag
  uiting : Wetgeving.Grondwet.Art7_Uiting

/-- De feiten over een vergund seksbedrijf waaraan 3:9 toetst. Of een ander artikel is overtreden,
volgt uit dat artikel. -/
@[artikel "3:9"]
structure art3_9_Feiten where
  vergunning : art3_3_Vergunning
  /-- De gegevens van 3:8 lid 1 zoals het bedrijf feitelijk is. -/
  feitelijk : art3_8_Gegevens := vergunning.gegevens
  /-- 3:10: een verandering is zo spoedig mogelijk gemeld (open norm) -/
  gemeld : Bool := false
  /-- lid 1 a: gegevens zo onjuist of onvolledig dat anders beslist zou zijn (oordeel) -/
  onjuisteGegevens : Bool := false
  /-- De dag van een aanvraag om verlenging en van het besluit daarop (3:11 lid 2). -/
  verlenging : Option Dag × Option Dag := (none, none)
  /-- lid 1 b: strijd met een ander wettelijk voorschrift dan de bevoegdheidsregel van 3:2 en
  3:5 lid 3, die hieronder worden uitgerekend -/
  anderszinsOnrechtmatigVerleend : Bool := false
  advertenties : List art3_13_Advertentie := []
  /-- lid 1 d en lid 2 f: feiten wettigen de vrees voor gevaar voor … (oordeel) -/
  vreesVoorGevaar : Gevaar → Bool := fun _ => false
  /-- lid 1 f -/
  opVerzoek : Bool := false
  /-- 3:14, 3:15 en 3:17; verplicht bij een prostitutiebedrijf -/
  prostitutie : Option art3_9_Prostitutiefeiten := none
  prostitutieIngevuld :
    art3_2_prostitutiebedrijf feitelijk.activiteit → prostitutie.isSome = true := by decide
  /-- 3:12: het afwijkende sluitingsrooster uit de vergunning, en wie is toegelaten. Of
  die persoon bezoeker is, volgt uit 3:2. -/
  sluitingsrooster : Option (Moment → Bool) := none
  toegelaten : List Aanwezige := []
  /-- 3:8 lid 2: afschrift zichtbaar binnen, vergunning zichtbaar buiten -/
  vergunningZichtbaar : Bool × Bool := (true, true)
  /-- lid 2 a: de nummers van de voorschriften en beperkingen waarmee in strijd is gehandeld -/
  geschondenVoorschriften : List Nat := []
  /-- lid 2 b: gewijzigde voorschriften, omstandigheden of inzichten maken het beschermde belang
  zwaarder (oordeel) -/
  wijzigingMaaktBeschermdeBelangenZwaarder : Bool := false
  /-- 3:8a: het sluitingsbevel, als dat er is, en per moment of iemand het aanbrengen of het aangeplakt
  blijven van het afschrift verhindert (lid 3). Wie is toegelaten staat in `toegelaten`. -/
  sluiting : Option art3_8a_Sluiting := none
  afschriftVerhinderd : List (Moment × Bool × Bool) := []
  /-- 3:18, 3:19 en 3:21: gedragingen bij het bedrijf. Lid 2 onder d zegt niet wie de bepaling moet hebben
  overtreden; ook een overtreding door een prostituee of klant telt. -/
  prostitueesGedrag : List art3_18_Gedraging := []
  straatgedrag : List art3_19_Gedraging := []
  klanten : List art3_21_Gedraging := []
  /-- 3:22: uitstallingen door de exploitant als rechthebbende -/
  uitstallingen : List art3_22_Geval := []
  /-- lid 2 e: gehandeld in strijd met een maatregel uit het bedrijfsplan -/
  bedrijfsplanmaatregelOvertreden : Bool := false
  /-- lid 2 g -/
  belemmertToezicht : Bool := false
  /-- lid 2 h: de veroordelingen van wie bij het bedrijf tewerkgesteld zijn -/
  veroordelingenTewerkgestelden : List Veroordeling := []
  /-- lid 2 i: de laatste dag waarop de vergunning is gebruikt; `none`: nog nooit -/
  laatstGebruikt : Option Dag := none

/-- Een nadere regel van 3:2a. Er is er geen gevonden
(`Wetgeving.APVNissewaard2020.Onderzoek.Hoofdstuk3.grondslagen`). -/
@[artikel "3:2a"]
structure art3_2a_NadereRegel where
  orgaan : Bestuursorgaan := .college
  looptijd : Looptijd
  /-- Of het bedrijf zich aan de regel houdt. -/
  nageleefd : art3_9_Feiten → Bool

/-- De regel is op dag `nu` geldend, door het college vastgesteld en overtreden. -/
def art3_2a_NadereRegel.overtreden (r : art3_2a_NadereRegel) (f : art3_9_Feiten) (nu : Dag) : Bool :=
  r.orgaan == art3_2a_bevoegd && r.looptijd.geldtOp (Kalender.datumVan nu) && !r.nageleefd f

/-- Het register met alleen de vergunning van dit bedrijf. -/
def art3_9_Feiten.register (f : art3_9_Feiten) : Vergunningenregister := [(f.vergunning, f.verlenging)]

/-- Het bedrijf zoals het feitelijk wordt uitgeoefend. -/
def art3_9_Feiten.uitoefening (f : art3_9_Feiten) : Uitoefening :=
  ⟨f.feitelijk.exploitant, f.feitelijk.activiteit, f.feitelijk.adres, f.feitelijk.inrichting⟩

/-- De seksinrichting van het bedrijf. Een adres als `inrichting` in de gegevens van 3:8 lid 1 is dat van
een seksinrichting; zonder zo'n adres is er geen. -/
def art3_9_Feiten.ruimte (f : art3_9_Feiten) : Ruimte :=
  let aanwezig := f.feitelijk.inrichting.isSome
  ⟨f.feitelijk.activiteit, aanwezig, aanwezig, aanwezig⟩

/-- Overtredingen van 3:14 lid 1, 3:15 en 3:17 bij een prostitutiebedrijf. -/
def art3_9_Feiten.prostitutieAny (f : art3_9_Feiten) (g : art3_9_Prostitutiefeiten → Bool) :
    Bool :=
  decide (art3_2_prostitutiebedrijf f.feitelijk.activiteit) && f.prostitutie.any g

/-- APV 3:9 lid 1 onder c: strijd met 3:10, 3:13 onder a, 3:14 lid 1, 3:15, 3:17 lid 1 of 3:17
lid 2, onderdeel b, aanhef en onder 1°, op dag `nu`. De aanhef van b eist een deugdelijke
administratie. -/
@[artikel "3:9" 1]
def art3_9_lid1_c (f : art3_9_Feiten) (nu : Dag) : Bool :=
  let v := f.vergunning.gegevens
  decide (art3_10_overtreding f.vergunning f.feitelijk f.gemeld) ||
    f.advertenties.any (art3_13_a_overtreding · v.telefoon v.nummer) ||
    f.prostitutieAny fun p =>
      p.prostituees.any (art3_14_lid1_overtreding true · (Kalender.datumVan nu)) ||
        !art3_15_nageleefd p f.feitelijk.activiteit f.feitelijk.inrichting ||
        p.aanwezigheid.any (fun (exploitant, beheerder) =>
          art3_17_lid1_overtreding true exploitant beheerder) ||
        !(p.zorgplichten.administratie.deugdelijk &&
          p.zorgplichten.administratie.actueleWerkzameProstituees)

/-- APV 3:9 lid 1 onder b: "in strijd met een wettelijk voorschrift … gegeven". Een vergunning van
een onbevoegd orgaan (3:2) of voor raamprostitutie (3:5 lid 3) is dat altijd. -/
@[artikel "3:9" 1]
def art3_9_lid1_b (f : art3_9_Feiten) : Bool :=
  !f.vergunning.bevoegdVerleend || !art3_5_lid3_verleenbaar f.vergunning.gegevens.activiteit ||
    f.anderszinsOnrechtmatigVerleend

/-- APV 3:9 lid 1 onder d: "feiten … die de vrees wettigen, dat het van kracht blijven van de
vergunning gevaar oplevert voor de openbare orde of veiligheid". -/
@[artikel "3:9" 1]
def art3_9_lid1_d (o : art3_9_Feiten) : Bool :=
  o.vreesVoorGevaar .openbareOrde || o.vreesVoorGevaar .veiligheid

/-- Overtreding van 3:8a leden 3 tot en met 5. Wie tijdens de sluiting een bezoeker toelaat, overtreedt lid
4 en de bezoeker lid 5 (`art3_8a_lid5_dan_lid4`). -/
def art3_9_Feiten.sluitingOvertreden (f : art3_9_Feiten) : Bool :=
  f.sluiting.any fun s =>
    f.toegelaten.any (fun a => decide (art3_8a_lid4_overtreding s f.ruimte a true false)) ||
      f.afschriftVerhinderd.any fun (t, aanbrengen, blijven) =>
        decide (art3_8a_lid3_overtreding s t.tijdstip aanbrengen blijven)

/-- APV 3:9 lid 2 onder d: strijd met een bepaling "bij of krachtens dit hoofdstuk": naast lid 1 onder c ook
3:3 lid 1, 3:8 lid 2, 3:8a, 3:12, 3:13, 3:14 lid 2, 3:17 lid 2, 3:18, 3:19, 3:21, 3:22 en de nadere
regels van 3:2a. -/
@[artikel "3:9" 2]
def art3_9_lid2_d (regels : List art3_2a_NadereRegel) (f : art3_9_Feiten) (nu : Dag) : Bool :=
  art3_9_lid1_c f nu || regels.any (·.overtreden f nu) ||
    decide (art3_3_lid1_overtreding f.register f.uitoefening nu) || f.sluitingOvertreden ||
    !art3_8_lid2_nageleefd f.vergunning f.vergunningZichtbaar.1 f.vergunningZichtbaar.2 ||
    f.advertenties.any (art3_13_overtreding · f.feitelijk.activiteit (some f.vergunning.gegevens)) ||
    f.toegelaten.any (fun a => art3_12_lid1_overtreding f.ruimte f.sluitingsrooster a true false ||
      art3_12_lid3_overtreding f.ruimte a.geboren a.op.datum true false) ||
    f.prostitutieAny (fun p => !art3_17_lid2_nageleefd p.zorgplichten (Kalender.datumVan nu) ||
      (!p.prostituees.isEmpty &&
        art3_14_lid2_overtreding f.register (some f.feitelijk.exploitant) nu)) ||
    f.prostitueesGedrag.any art3_18_overtreding ||
    f.straatgedrag.any (art3_19_overtreding f.register nu) ||
    f.klanten.any (art3_21_overtreding f.register nu) ||
    f.uitstallingen.any fun u => decide (art3_22_overtreding u.zeggenschap f.feitelijk.exploitant u.zaak
      u.handeling u.inOfOpZaak u.openlijk u.erotischPornografisch u.bekendgemaakt nu u.uiting)

/-- APV 3:9 lid 2 onder f: "… gevaar oplevert" (zonder te zeggen waarvoor). -/
@[artikel "3:9" 2]
def art3_9_lid2_f (vrees : Gevaar → Bool) : Bool :=
  vrees .openbareOrde || vrees .veiligheid || vrees .overig

/-- APV 3:9 lid 2 onder h: van wie bij het bedrijf tewerkgesteld is, is iemand onherroepelijk veroordeeld. -/
@[artikel "3:9" 2]
def art3_9_lid2_h (veroordelingen : List Veroordeling) (nu : Dag) : Bool :=
  veroordelingen.any (·.geweldZeden nu)

/-- APV 3:9 lid 2 onder a t/m i op dag `nu`. Bij i lopen de zes (kalender)maanden vanaf het laatste
gebruik, of vanaf de verlening als de vergunning nooit is gebruikt. -/
@[artikel "3:9" 2]
def art3_9_lid2_grond (regels : List art3_2a_NadereRegel) (f : art3_9_Feiten) (nu : Dag) :
    art3_9_lid2_Onderdeel → Bool
  | .a => f.vergunning.gegevens.voorschriften.any f.geschondenVoorschriften.contains
  | .b => f.wijzigingMaaktBeschermdeBelangenZwaarder
  | .c => f.feitelijk.exploitant != f.vergunning.gegevens.exploitant ||
      f.feitelijk.beheerder.any (some · != f.vergunning.gegevens.beheerder)
  | .d => art3_9_lid2_d regels f nu
  | .e => f.bedrijfsplanmaatregelOvertreden
  | .f => art3_9_lid2_f f.vreesVoorGevaar
  | .g => f.belemmertToezicht
  | .h => art3_9_lid2_h f.veroordelingenTewerkgestelden nu
  | .i => decide (Kalender.maandenLater (f.laatstGebruikt.getD f.vergunning.verleend) 6 ≤ nu)

/-- APV 3:8a lid 1 op dag `nu`: een seksinrichting waar "het seksbedrijf wordt geëxploiteerd zonder geldige
vergunning" (3:3 lid 1 is overtreden), of waar 3:9 lid 2 onder f of h geldt. -/
@[artikel "3:8a" 1]
def art3_8a_lid1_magSluiten (vs : Vergunningenregister) (u : Uitoefening) (nu : Dag)
    (vrees : Gevaar → Bool) (veroordelingenTewerkgestelden : List Veroordeling) : Bool :=
  u.inrichting.isSome && art3_8a_lid1_grond (decide (art3_3_lid1_overtreding vs u nu)) fun
    | .f => art3_9_lid2_f vrees
    | .h => art3_9_lid2_h veroordelingenTewerkgestelden nu
    | _ => false

/-- De vergunninghouder mag niet worden gesloten. Iemand anders op hetzelfde adres, of een bedrijf zonder
enige vergunning, wel. Een escortbedrijf heeft geen inrichting om te sluiten. -/
example :
    let nu := voorbeelddag.nr
    let vs : Vergunningenregister := [(voorbeeldVergunning, none, none)]
    let u : Uitoefening := ⟨1, voorbeeldVertoning, 0, some 0⟩
    let mag (vs : Vergunningenregister) (u : Uitoefening) :=
      art3_8a_lid1_magSluiten vs u nu (fun _ => false) []
    mag vs u = false ∧ mag vs { u with exploitant := 2 } = true ∧ mag [] u = true ∧
    mag [] ⟨1, voorbeeldEscort, 0, none⟩ = false ∧
    art3_8a_lid1_magSluiten vs u nu (· == .overig) [] = true := by decide +kernel

/-- Lid 2 onder f is ruimer dan lid 1 onder d: als intrekken verplicht is op grond van lid 1
onder d, dan is schorsen of intrekken op grond van lid 2 onder f ook mogelijk. Lid 2 onder f
voegt alleen iets toe voor ander gevaar dan voor openbare orde of veiligheid. -/
theorem art3_9_lid1_d_dan_lid2_f (o : art3_9_Feiten) :
    art3_9_lid1_d o = true → art3_9_lid2_f o.vreesVoorGevaar = true := by
  simp only [art3_9_lid1_d, art3_9_lid2_f, Bool.or_eq_true]
  intro h; exact Or.inl h

/-- APV 3:9 lid 1 onder e: "zich een omstandigheid voordoet als bedoeld in artikel 3:7, eerste
lid, onder a tot en met i". De peildatum is de dag van intrekking (3:7 lid 3). -/
@[artikel "3:9" 1]
def art3_9_lid1_e (s : art3_7_Situatie) : Bool :=
  [.a, .b, .c, .d, .e, .f, .g, .h, .i].any (art3_7_lid1_geldt s)

/-- APV 3:9 lid 1 onder g: strijd met het omgevingsplan of met een aanwijzing (3:4). Anders dan 3:7
lid 1 onder k noemt onder g een ontwerpwijziging niet. -/
@[artikel "3:9" 1]
def art3_9_lid1_g (s : art3_7_Situatie) (aanwijzing : Option art3_4_Aanwijzing) : Bool :=
  s.strijdMetPlan || !art3_4_vestigingToegestaan aanwijzing s.inrichting

/-- APV 3:9 lid 1: de vergunning **moet** worden ingetrokken. `s.peildatum` is de dag van de
intrekking (3:7 lid 3). -/
@[artikel "3:9" 1]
def art3_9_lid1_intrekken (f : art3_9_Feiten) (s : art3_7_Situatie)
    (aanwijzing : Option art3_4_Aanwijzing) : Bool :=
  f.onjuisteGegevens || art3_9_lid1_b f || art3_9_lid1_c f s.peildatum || art3_9_lid1_d f ||
    art3_9_lid1_e s || f.opVerzoek || art3_9_lid1_g s aanwijzing

/-- De discretionaire keuze van lid 2 wijkt voor de verplichte intrekking van lid 1. -/
@[artikel "3:9" 2]
def art3_9_lid2_magSchorsenOfIntrekken (regels : List art3_2a_NadereRegel) (f : art3_9_Feiten)
    (s : art3_7_Situatie) (aanwijzing : Option art3_4_Aanwijzing) : Bool :=
  !art3_9_lid1_intrekken f s aanwijzing &&
    [.a, .b, .c, .d, .e, .f, .g, .h, .i].any (art3_9_lid2_grond regels f s.peildatum)

/-- Het bedrijf van `voorbeeldVergunning`, zonder bijzonderheden. -/
def basisFeiten : art3_9_Feiten where
  vergunning := voorbeeldVergunning

example : art3_9_lid1_intrekken basisFeiten basisSituatie none = false ∧
    art3_9_lid2_magSchorsenOfIntrekken [] basisFeiten basisSituatie none = false := by decide +kernel

/-- Lid 2 volgt uit de feiten: een geschonden voorschrift dat in de vergunning staat, een bezoeker
van 17, een voor mensenhandel (art. 273f Sr) veroordeelde medewerker en zes maanden ongebruik geven
de bevoegdheid. Een voorschrift dat niet in de vergunning staat, een bezoeker van 18, een voor
diefstal veroordeelde en vijf weken ongebruik niet. -/
theorem art3_9_lid2_grondenUitFeiten :
    let mag (f : art3_9_Feiten) := art3_9_lid2_magSchorsenOfIntrekken [] f basisSituatie none
    let bezoeker (d : Datum) := mag { basisFeiten with
      toegelaten := [{ op := .inPeilweek .maandag 20 0, geboren := d }] }
    let medewerker (artikel : Nat) := mag { basisFeiten with veroordelingenTewerkgestelden :=
      [⟨voorbeeldVonnis (Datum.nr ⟨2010, 1, 4⟩) [], [.boek2 { artikel := { nummer := artikel, letter := some 'f' } }]⟩] }
    mag { basisFeiten with geschondenVoorschriften := [4] } = true ∧
    mag { basisFeiten with geschondenVoorschriften := [5] } = false ∧
    bezoeker ⟨2006, 6, 1⟩ = true ∧ bezoeker ⟨2006, 1, 1⟩ = false ∧
    medewerker 273 = true ∧ medewerker 310 = false ∧
    mag { basisFeiten with vergunning := { voorbeeldVergunning with
      verleend := Datum.nr ⟨2023, 8, 9⟩ } } = true := by decide +kernel

/-- Lid 1 onder c volgt uit de genoemde artikelen: een niet gemelde nieuwe beheerder of een
advertentie zonder vergunningnummer verplicht tot intrekking. Een advertentie met een extra
telefoonnummer (3:13 onder b) geeft alleen de bevoegdheid van lid 2 onder d. -/
example :
    let moet (f : art3_9_Feiten) := art3_9_lid1_intrekken f basisSituatie none
    let advertentie (telefoon : List Nat) (nummer : Option Nat) := { basisFeiten with advertenties :=
      [{ telefoonnummers := telefoon, vergunningnummer := nummer, bedrijfsnaamVermeld := true
         biedtOnveiligeSeksAan := false, garandeertSoaVrij := false }] }
    let anderNummer := advertentie [10, 11] (some 7)
    let nieuweBeheerder := { basisFeiten with
      feitelijk := { voorbeeldVergunning.gegevens with beheerder := some 3 } }
    moet nieuweBeheerder = true ∧ moet { nieuweBeheerder with gemeld := true } = false ∧
    moet (advertentie [10] none) = true ∧
    moet anderNummer = false ∧
    art3_9_lid2_magSchorsenOfIntrekken [] anderNummer basisSituatie none = true := by decide +kernel

/-- Een escortbedrijf met een vergunning van het college. -/
def voorbeeldEscortFeiten (p : art3_9_Prostitutiefeiten) : art3_9_Feiten where
  vergunning := { voorbeeldVergunning with
    gegevens := { voorbeeldVergunning.gegevens with activiteit := voorbeeldEscort, inrichting := none }
    object := {}, namens := .college }
  prostitutie := some p
  prostitutieIngevuld := fun _ => rfl

/-- Bij een prostitutiebedrijf beslissen 3:14, 3:15 en 3:17 mee: een prostituee zonder verblijfsrecht,
een bedrijfsplan zonder condooms of een ondeugdelijke administratie verplicht tot intrekking. Een
verhuuradministratie die niet actueel is (3:17 lid 2 b onder 2°) geeft alleen de bevoegdheid van lid 2. -/
example :
    let p : art3_9_Prostitutiefeiten := {
      prostituees := [{ geboren := ⟨1998, 1, 1⟩ }], plan := some voorbeeldBedrijfsplan
      zorgplichten := voorbeeld3_17 }
    let moet (p : art3_9_Prostitutiefeiten) :=
      art3_9_lid1_intrekken (voorbeeldEscortFeiten p) basisSituatie none
    let mag (p : art3_9_Prostitutiefeiten) :=
      art3_9_lid2_magSchorsenOfIntrekken [] (voorbeeldEscortFeiten p) basisSituatie none
    let administratie (a : art3_17_Administratie) :=
      { p with zorgplichten := { voorbeeld3_17 with administratie := a } }
    moet p = false ∧ mag p = false ∧
    moet { p with prostituees := [{ geboren := ⟨1998, 1, 1⟩
                                    verblijf := { status := .andere } }] } = true ∧
    moet { p with plan := some { voorbeeldBedrijfsplan with waarborgen :=
      { voorbeeldBedrijfsplan.waarborgen with condooms := [[]] } } } = true ∧
    moet (administratie ⟨false, true, true, true, true⟩) = true ∧
    moet (administratie ⟨true, true, false, true, true⟩) = false ∧
    mag (administratie ⟨true, true, false, true, true⟩) = true := by decide +kernel

/-- Lid 2 onder d volgt ook uit 3:8a, 3:18, 3:19 en 3:21. Een bezoeker tijdens een sluiting, een klant die
buiten een inrichting op straat wordt bediend en raamprostitutie tellen; een bezoeker na de sluiting en een
klant in de vergunde inrichting niet. Een nadere regel telt alleen binnen haar looptijd. -/
example :
    let d (f : art3_9_Feiten) := art3_9_lid2_d [] f voorbeelddag.nr
    let bezoek : Moment := .inPeilweek .maandag 20 0
    let gesloten (tot : Nat) := d { basisFeiten with
      toegelaten := [{ op := bezoek, geboren := ⟨1990, 1, 1⟩ }]
      sluiting := some ⟨.algeheel, bezoek.tijdstip - 60, some tot⟩ }
    let klant (g : art3_21_Gedraging) := d { basisFeiten with klanten := [g] }
    let regel (van : Datum) := art3_9_lid2_d
      [{ looptijd := ⟨van, none⟩, nageleefd := fun _ => false }] basisFeiten voorbeelddag.nr
    d basisFeiten = false ∧
    gesloten (bezoek.tijdstip + 60) = true ∧ gesloten bezoek.tijdstip = false ∧
    klant { gebruiktDiensten := true, plaats := H1.voorbeeldPlantsoen, opOfAanPlaats := true } =
      true ∧
    klant { gebruiktDiensten := true, inAnderePubliekToegankelijkePlaats := true
            inInrichting := some 0 } = false ∧
    d { basisFeiten with prostitueesGedrag := [{ dringtZichOp := true }] } = true ∧
    regel ⟨2024, 1, 1⟩ = true ∧ regel ⟨2024, 3, 1⟩ = false := by decide +kernel

/-- 3:7 lid 1 onder k telt een bekendgemaakte ontwerpwijziging, 3:9 lid 1 onder g niet: zo'n ontwerp
houdt een nieuwe vergunning tegen maar kost een bestaande niet. -/
theorem art3_9_lid1_g_zonder_ontwerp (s : art3_7_Situatie) (a : Option art3_4_Aanwijzing) (o) :
    art3_9_lid1_g { s with ontwerpen := o } a = art3_9_lid1_g s a := rfl

/-- 3:9 lid 1 onder e neemt 3:7 lid 1 onder j (maximum bereikt) niet over: een volle
gemeente is geen reden om bestaande vergunningen in te trekken. -/
theorem art3_9_lid1_e_zonder_maximum :
    let s := { basisSituatie with maxima := ⟨some 0, some 0⟩ }
    art3_7_lid1_weigeren s = true ∧ art3_9_lid1_e s = false := by decide +kernel

/-- De gebiedsbeperking volgt uit 3:4 zelf. De opsomming van 3:7 lid 1 bevat deze grond niet.
3:9 lid 1 g verplicht intrekking bij strijd met de aanwijzing. -/
theorem art3_4_buiten_gebied_niet_weigeren_wel_intrekken :
    art3_7_lid1_weigeren basisSituatie = false ∧
    art3_4_vestigingToegestaan (some ⟨fun _ => false⟩) (some 0) = false ∧
    art3_9_lid1_intrekken basisFeiten basisSituatie (some ⟨fun _ => false⟩) = true := by
  decide +kernel

/-- 3:9 lid 2 onder c ("een niet in de vergunning vermelde persoon [is] exploitant of beheerder
geworden") is altijd ook een meldplichtige wijziging onder 3:10. Wie niet meldt, handelt
daarnaast in strijd met 3:10, en dat is een verplichte intrekkingsgrond (3:9 lid 1 onder c). -/
theorem art3_9_lid2_c_dan_meldplicht (v : art3_3_Vergunning) (f : art3_8_Gegevens)
    (h : f.exploitant ≠ v.gegevens.exploitant ∨ f.beheerder ≠ v.gegevens.beheerder) :
    art3_10_meldplichtig v f := by
  intro heq
  subst heq
  cases h <;> contradiction

/-- APV 3:10 tweede zin: "Deze verleent een gewijzigde vergunning, als het seksbedrijf aan de
vereisten voldoet." Vereisten zijn hier de dwingende eisen: geen weigeringsgrond van 3:7 lid 1 in de
gewijzigde situatie `s`, geen raamprostitutie (3:5 lid 3) en bij een prostitutiebedrijf een bedrijfsplan
volgens 3:15. Nummer en geldigheidsduur blijven gelijk. -/
@[artikel "3:10"]
def art3_10_gewijzigd (v : art3_3_Vergunning) (f : art3_8_Gegevens) (s : art3_7_Situatie) :
    Option art3_3_Vergunning :=
  if !art3_7_lid1_weigeren s && art3_5_lid3_verleenbaar f.activiteit &&
      (!decide (art3_2_prostitutiebedrijf f.activiteit) || art3_15_planVoldoet s.bedrijfsplan) &&
      f.exploitant == v.gegevens.exploitant then
    some { v with
      gegevens := { f with geldigTot := some v.geldigTot, nummer := v.gegevens.nummer }
      duurVermeld := rfl }
  else none

/-- Een nieuwe beheerder van 20 krijgt geen gewijzigde vergunning, een van 30 wel. -/
example :
    let f := { voorbeeldVergunning.gegevens with beheerder := some 3 }
    let gewijzigd (geboren : Datum) := (art3_10_gewijzigd voorbeeldVergunning f
      { basisSituatie with beheerder := some { geboren := geboren } }).isSome
    gewijzigd ⟨2004, 1, 1⟩ = false ∧ gewijzigd ⟨1994, 1, 1⟩ = true := by decide +kernel

/-- Na een gewijzigde vergunning is er voor dezelfde gegevens geen meldplicht meer. -/
theorem art3_10_na_wijziging_geen_meldplicht (v w : art3_3_Vergunning) (f : art3_8_Gegevens)
    (s : art3_7_Situatie)
    (hf : f.geldigTot = some v.geldigTot) (hn : f.nummer = v.gegevens.nummer)
    (h : art3_10_gewijzigd v f s = some w) : ¬ art3_10_meldplichtig w f := by
  unfold art3_10_gewijzigd at h
  split at h
  · cases h
    intro hne
    apply hne
    cases f; simp_all
  · contradiction

/-! ## APV 3:11 Verlenging vergunning -/

/-- APV 3:11 lid 1: actuele stukken die het bevoegde orgaan al heeft voldoen ook voor de
verlengingsaanvraag. Dezelfde toets van 3:6 en 3:15 lid 3 geldt daarna voor het dossier. -/
@[artikel "3:11" 1]
def art3_11_lid1_aanvraagVolledig (r : art3_6_Aanvraag) (bijOrgaan bijOrgaanBeheerder :
    List art3_6_Stukken) (aanvullendBijOrgaan planBijOrgaan : Bool) : Bool :=
  art3_6_volledig { r with
    stukken := r.stukken ++ bijOrgaan
    beheerder := r.beheerder.map fun (v, s) => (v, s ++ bijOrgaanBeheerder)
    aanvullendGeleverd := r.aanvullendGeleverd || aanvullendBijOrgaan
    bedrijfsplanOvergelegd := r.bedrijfsplanOvergelegd || planBijOrgaan }

/-- Wie bij de verlenging niets overlegt, kan volstaan met het dossier van het orgaan, maar niet met
een identiteitskaart die intussen is verlopen. -/
example :
    let r := { voorbeeldEscortAanvraag with stukken := [] }
    art3_11_lid1_aanvraagVolledig r [voorbeeldStukken] [] false false = true ∧
    art3_11_lid1_aanvraagVolledig r
      [{ voorbeeldStukken with identiteitsbewijs := .identiteitskaart false }] [] false false =
      false := by decide +kernel

/-- Een aanvraag om verlenging, met wat het bevoegde orgaan al heeft (3:11 lid 1). -/
@[artikel "3:11"]
structure art3_11_Aanvraag where
  aanvraag : art3_6_Aanvraag
  bijOrgaan : List art3_6_Stukken := []
  bijOrgaanBeheerder : List art3_6_Stukken := []
  aanvullendBijOrgaan : Bool := false
  planBijOrgaan : Bool := false

def art3_11_Aanvraag.volledig (r : art3_11_Aanvraag) : Bool :=
  art3_11_lid1_aanvraagVolledig r.aanvraag r.bijOrgaan r.bijOrgaanBeheerder r.aanvullendBijOrgaan
    r.planBijOrgaan

/-- 3:11 lid 1: verlenging volgens 3:3, 3:5, 3:6 en 3:7. `maaktGebruikVanLid5`: het orgaan kiest ervoor te
weigeren; dat kan alleen als 3:7 lid 5 die ruimte geeft. -/
@[artikel "3:11" 1]
def art3_11_lid1_verleng (v : art3_3_Vergunning) (s : art3_7_Situatie) (nieuwTot : Dag)
    (r : art3_11_Aanvraag) (maaktGebruikVanLid5 : Bool) : Option art3_3_Vergunning :=
  if r.volledig && !(maaktGebruikVanLid5 && art3_7_lid5_magWeigeren s) &&
      art3_5_lid3_verleenbaar v.gegevens.activiteit && !art3_7_lid1_weigeren s then
    art3_3_lid8_verleng v nieuwTot
  else none

/-- Verlengen kan niet met een onvolledig dossier. Zonder grond van 3:7 lid 5 heeft de wens om te weigeren
geen gevolg. -/
theorem art3_11_lid1_volledigDossier :
    let r : art3_11_Aanvraag := { aanvraag := { voorbeeldEscortAanvraag with stukken := [] } }
    let verlengd (r : art3_11_Aanvraag) (kiest : Bool) := (art3_11_lid1_verleng voorbeeldVergunning
      basisSituatie (Datum.nr ⟨2030, 1, 5⟩) r kiest).isSome
    verlengd r false = false ∧ verlengd { r with bijOrgaan := [voorbeeldStukken] } false = true ∧
    verlengd { r with bijOrgaan := [voorbeeldStukken] } true = true := by decide +kernel

/-- APV 3:11 lid 2: "Als ten minste twaalf weken voorafgaand aan de vervaltermijn van de
vergunning verlenging van de vergunning is aangevraagd, blijft de vergunning van kracht totdat
op de aanvraag om verlenging is besloten." -/
@[artikel "3:11" 2]
def art3_11_lid2_vanKracht (v : art3_3_Vergunning) (aanvraag besluit : Option Dag) (t : Dag) :
    Prop :=
  v.verleend ≤ t ∧
    (t < v.geldigTot ∨
     ∃ a, aanvraag = some a ∧ a + weken 12 ≤ v.geldigTot ∧ ∀ b, besluit = some b → t < b)

theorem eersteVanaf_le (telt : Dag → Bool) :
    ∀ (n : Nat) (d : Dag), AlgemeneTermijnenwet.eersteVanaf telt n d ≤ d + n
  | 0, d => Nat.le_refl d
  | n + 1, d => by
    unfold AlgemeneTermijnenwet.eersteVanaf
    split
    · exact Nat.le_add_right ..
    · have := eersteVanaf_le telt n (d + 1)
      simp only [Dag] at *; omega

/-- Wie op tijd verlenging vraagt en tijdig een besluit krijgt (3:3 lid 3, van overeenkomstige
toepassing via 3:11 lid 1), heeft na de vervaldatum hoogstens twaalf weken "verlengde werking", plus
de verschuiving van de Algemene termijnenwet. -/
theorem art3_11_lid2_hoogstens_twaalf_weken_na_verval (v : art3_3_Vergunning) (a b t : Dag)
    (ver : art3_3_Verlenging) (htijdig : b ≤ art3_3_lid3_uitersteBeslisdatum a ver)
    (h : art3_11_lid2_vanKracht v (some a) (some b) t) :
    t < v.geldigTot + weken 12 + AlgemeneTermijnenwet.zoekruimte := by
  have hm := ver.maximaal
  have hv := eersteVanaf_le AlgemeneTermijnenwet.teltMee AlgemeneTermijnenwet.zoekruimte
    (art3_3_lid3_nominaleEinddag a ver)
  simp only [art3_3_lid3_uitersteBeslisdatum, AlgemeneTermijnenwet.verschuif] at htijdig
  have hb' := Nat.le_trans htijdig hv
  obtain ⟨_, h | ⟨a', ha, hop, hb⟩⟩ := h
  · exact Nat.lt_of_lt_of_le h (Nat.le_trans (Nat.le_add_right ..) (Nat.le_add_right ..))
  · cases ha
    have := hb b rfl
    simp only [art3_3_lid3_nominaleEinddag, weken, Dag] at *
    omega

/-- Zonder verdaging van de beslistermijn voegt 3:11 lid 2 niets toe als vóór het einde van de twaalf
weken beslist wordt: de vergunning vervalt dan nooit vóór het besluit. -/
theorem art3_11_lid2_zonder_verdaging_overbodig (v : art3_3_Vergunning) (a b t : Dag)
    (htijdig : b ≤ art3_3_lid3_nominaleEinddag a) (hop : a + weken 12 ≤ v.geldigTot)
    (ht : t < b) : t < v.geldigTot := by
  simp only [art3_3_lid3_nominaleEinddag, art3_3_geenVerlenging, weken, Dag] at *
  omega

/-- De Algemene termijnenwet maakt lid 2 ook zonder verdaging soms nodig. Aangevraagd op 5 januari
2024, precies twaalf weken voor het verval op Goede Vrijdag: het orgaan mag tot en met 2 april
beslissen, en tweede paasdag valt dan na het verval. Alleen lid 2 houdt de vergunning van kracht. -/
example :
    let v := { voorbeeldVergunning with
      verleend := 0, geldigTot := Datum.nr ⟨2024, 3, 29⟩, duurVermeld := rfl
      gegevens := { voorbeeldVergunning.gegevens with geldigTot := some (Datum.nr ⟨2024, 3, 29⟩) } }
    let a := Datum.nr ⟨2024, 1, 5⟩
    let paasmaandag := Datum.nr ⟨2024, 4, 1⟩
    paasmaandag < art3_3_lid3_uitersteBeslisdatum a ∧ v.vanKracht paasmaandag = false ∧
    v.vanKracht paasmaandag (some a) (some (Datum.nr ⟨2024, 4, 2⟩)) = true := by decide +kernel

/-- Te laat aangevraagd (minder dan twaalf weken voor het verval): geen verlengde werking. -/
theorem art3_11_lid2_te_laat_aangevraagd (v : art3_3_Vergunning) (a t : Dag) (besluit : Option Dag)
    (hlaat : v.geldigTot < a + weken 12) (h : art3_11_lid2_vanKracht v (some a) besluit t) :
    t < v.geldigTot := by
  obtain ⟨_, h | ⟨a', ha, hop, _⟩⟩ := h
  · exact h
  · cases ha
    exact False.elim (Nat.not_lt.mpr hop hlaat)

/-- 3:11 lid 1 past 3:5 en 3:7 toe op een verlenging. Letterlijk gelezen telt de eigen,
nog lopende vergunning dan mee in de stand. Is het maximum precies vol, dan moet een
verlenging verplicht worden geweigerd (3:7 lid 1 onder j), ook al komt er geen bedrijf bij.
Zie BEVINDINGEN_H3.md. -/
theorem art3_11_verlenging_bij_vol_maximum_geweigerd (s : art3_7_Situatie) (n : Nat)
    (hm : s.maxima.prostitutiebedrijven = some n) (hs : s.stand.prostitutiebedrijven = n)
    (hp : s.soort.prostitutie = true) : art3_7_lid1_weigeren s = true := by
  apply art3_7_lid1_j_maximum
  simp [art3_5_maximumBereikt, hm, hs, hp]

end Wetgeving.APVNissewaard2020.H3

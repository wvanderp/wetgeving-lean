import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender
import Wetgeving.Rijk.RijkswetNederlanderschap.H01.Begrippen

/-!
# Rijkswet op het Nederlanderschap, hoofdstuk 2: verkrijging van rechtswege

Bron: zie `H01/Begrippen.lean`. De overgangsregels van art. 27 staan bij art. 3.
-/

namespace Wetgeving.RijkswetNederlanderschap

/-! ## Art. 3: geboorte -/

/-- Art. 3 lid 1: een ouder is Nederlander op de dag van de geboorte, of was dat bij zijn eerdere overlijden. -/
@[artikel "3" 1]
def art3_lid1_nederlander (geboren : Dag) (ouders : List Ouder) : Bool := ouders.any (·.nederlander geboren)

/-- Eén Nederlandse ouder is genoeg, vader of moeder. -/
theorem art3_lid1_eenOuder (g : Dag) (o : Ouder) (os : List Ouder) (h : o.nederlander g = true) :
    art3_lid1_nederlander g (o :: os) = true := by simp [art3_lid1_nederlander, h]

/-- Art. 3 lid 2: het in het Koninkrijk (of op een daar te boek gesteld schip of vliegtuig) gevonden kind geldt als
kind van een Nederlander, tenzij binnen vijf jaren blijkt dat het door geboorte een vreemde nationaliteit heeft.
De dag van vinden telt mee. -/
@[artikel "3" 2]
def art3_lid2_vondeling (gevondenIn : Plaats) (aanBoord : Bool) (gevonden : Dag) (gebleken : Option Dag) : Bool :=
  (gevondenIn.koninkrijk || aanBoord) && !gebleken.any fun d => decide (d < Kalender.jarenLater gevonden 5)

/-- Wat na vijf jaar blijkt, verandert niets meer. -/
theorem art3_lid2_definitief (p : Plaats) (g d : Dag) (hp : p.koninkrijk = true)
    (h : Kalender.jarenLater g 5 ≤ d) : art3_lid2_vondeling p false g (some d) = true := by
  simp [art3_lid2_vondeling, hp, h]

/-- Art. 3 lid 3 voor één ouder: hoofdverblijf van de ouder bij de geboorte van het kind, en van een grootouder bij de
geboorte van de ouder. -/
@[artikel "3" 3]
structure Generatie where
  ouderBijGeboorteKind : Plaats
  grootouderBijGeboorteOuder : Plaats
  deriving DecidableEq, Repr

/-- Art. 3 lid 3 met art. 27 lid 2: de derde generatie in het Koninkrijk, geboren vanaf 1 april 2003. -/
@[artikel "3" 3, artikel "27" 2]
def art3_lid3_nederlander (geboren : Dag) (kind : Plaats) (ouders : List Generatie) : Bool :=
  decide (inwerkingtreding2003 ≤ geboren) && kind.koninkrijk &&
    ouders.any fun o => o.ouderBijGeboorteKind.koninkrijk && o.grootouderBijGeboorteOuder.koninkrijk

/-- Art. 27 lid 1: art. 3 geldt voor kinderen die na de inwerkingtreding zijn geboren, dus vanaf 1 januari 1985. -/
@[artikel "27" 1]
def art27_lid1_vanToepassing (geboren : Dag) : Bool := decide (inwerkingtreding ≤ geboren)

/-- Art. 3 als geheel, voor een kind waarvan de ouders bekend zijn. -/
@[artikel "3"]
def art3_nederlander (geboren : Dag) (kind : Plaats) (ouders : List Ouder) (generaties : List Generatie) : Bool :=
  art27_lid1_vanToepassing geboren &&
    (art3_lid1_nederlander geboren ouders || art3_lid3_nederlander geboren kind generaties)

/-- Een vader die drie maanden voor de geboorte als Nederlander overlijdt, geeft het Nederlanderschap door. -/
example : art3_nederlander (Datum.nr ⟨2024, 2, 1⟩) .elders
    [{ bezit := [{ vanaf := Datum.nr ⟨1990, 5, 1⟩ }], overleden := some (Datum.nr ⟨2023, 11, 1⟩) }] [] = true := by
  decide +kernel

/-! ## Wanneer een rechterlijke uitspraak het Nederlanderschap geeft -/

/-- Een rechtsmiddel, met de dag van de uitspraak daarop als die er al is. -/
structure Rechtsmiddel where
  ingesteld : Dag
  uitspraak : Option Dag := none
  deriving DecidableEq, Repr

/-- De loop van een zaak over ouderschap of adoptie. -/
structure Rechtsgang where
  eersteAanleg : Dag
  hogerBeroep : Option Rechtsmiddel := none
  cassatie : Option Rechtsmiddel := none
  deriving DecidableEq, Repr

/-- De laatste dag van de "periode van drie maanden, te rekenen van de dag van de uitspraak". Interpretatiekeuze: de
Algemene termijnenwet verlengt haar als zij in een weekend of op een feestdag eindigt. -/
def laatsteDag (uitspraak : Dag) : Option Dag := AlgemeneTermijnenwet.einddag uitspraak (.maanden 3)

/-- Is het rechtsmiddel binnen drie maanden na de uitspraak ingesteld? -/
def Rechtsmiddel.tijdig (r : Rechtsmiddel) (uitspraak : Dag) : Bool :=
  (laatsteDag uitspraak).any fun e => decide (r.ingesteld ≤ e)

/-- Art. 4 lid 1 en art. 5: de dag van verkrijging bij een uitspraak in het Koninkrijk. Dat is de dag na drie maanden,
na tijdig hoger beroep de dag na drie maanden vanaf die uitspraak, en na tijdige cassatie de dag van de uitspraak in
cassatie. `none` zolang op een rechtsmiddel niet is beslist. -/
@[artikel "4" 1, artikel "5", artikel "5a" 2, artikel "5b" 2]
def Rechtsgang.verkrijgingsdag (g : Rechtsgang) : Option Dag :=
  match g.hogerBeroep.filter (·.tijdig g.eersteAanleg) with
  | none => (laatsteDag g.eersteAanleg).map (· + 1)
  | some hb => hb.uitspraak.bind fun u =>
      match g.cassatie.filter (·.tijdig u) with
      | none => (laatsteDag u).map (· + 1)
      | some c => c.uitspraak

/-- Zolang op tijdig hoger beroep niet is beslist, is er geen verkrijging. -/
theorem verkrijgingsdag_wachtOpHogerBeroep (ea i : Dag) (c : Option Rechtsmiddel)
    (h : (Rechtsmiddel.mk i none).tijdig ea = true) :
    Rechtsgang.verkrijgingsdag ⟨ea, some ⟨i, none⟩, c⟩ = none := by
  simp [Rechtsgang.verkrijgingsdag, Option.filter, h]

/-- Uitspraak op 9 november 2023, geen beroep: de drie maanden eindigen op vrijdag 9 februari 2024 en het kind is Nederlander
vanaf de dag erna. -/
example : Rechtsgang.verkrijgingsdag { eersteAanleg := Datum.nr ⟨2023, 11, 9⟩ } = some (Datum.nr ⟨2024, 2, 10⟩) := by
  decide +kernel

/-- Uitspraak op 10 november 2023: de drie maanden eindigen op zaterdag 10 februari en lopen door tot maandag. Zonder de
Algemene termijnenwet zou het kind al op zondag Nederlander zijn, terwijl beroep op maandag nog op tijd is. -/
example : Rechtsgang.verkrijgingsdag { eersteAanleg := Datum.nr ⟨2023, 11, 10⟩ } = some (Datum.nr ⟨2024, 2, 13⟩) := by
  decide +kernel

/-! ## Art. 4: vaststelling van het ouderschap, erkenning en wettiging -/

/-- De uitspraak waarmee het ouderschap is vastgesteld. -/
@[artikel "4" 1]
inductive Vaststellingsuitspraak where
  | nederlands (gang : Rechtsgang)
  | buitenlands (eersteAanleg : Dag) (krachtVanGewijsde : Option Dag)
  deriving DecidableEq, Repr

def Vaststellingsuitspraak.eersteAanleg : Vaststellingsuitspraak → Dag
  | .nederlands g => g.eersteAanleg
  | .buitenlands d _ => d

/-- Art. 4 lid 1, tweede en derde zin: de dag van verkrijging. -/
@[artikel "4" 1]
def Vaststellingsuitspraak.dag : Vaststellingsuitspraak → Option Dag
  | .nederlands g => g.verkrijgingsdag
  | .buitenlands _ k => k

/-- Art. 4 lid 1: de dag waarop het kind Nederlander wordt, als het bij de uitspraak in eerste aanleg minderjarig was en
de ouder op die dag Nederlander is of bij zijn overlijden was. De vaststelling moet in stand zijn gebleven. -/
@[artikel "4" 1]
def art4_lid1_nederlanderVanaf (geboren : Datum) (verbintenis : Option Verbintenis) (u : Vaststellingsuitspraak)
    (inStand : Bool) (ouder : Ouder) : Option Dag :=
  u.dag.filter fun d => inStand && !art1_lid1_b_meerderjarig geboren verbintenis u.eersteAanleg && ouder.nederlander d

/-- De erkenning of wettiging van een minderjarige vreemdeling door een Nederlander, na de geboorte. -/
@[artikel "4"]
inductive Afstamming where
  | erkenning (op : Dag) (biologischOuderschapAangetoond : Option Dag := none)
  /-- Lid 3: wettiging zonder erkenning. -/
  | wettiging (op : Dag)
  deriving DecidableEq, Repr

/-- Art. 4 lid 2: erkend voor de leeftijd van zeven jaar. -/
@[artikel "4" 2]
def art4_lid2_voorZeven (geboren : Datum) (op : Dag) : Bool := !oud geboren 7 op

/-- Art. 4 lid 4: het biologische ouderschap is bij de erkenning of binnen een jaar daarna aangetoond. -/
@[artikel "4" 4]
def art4_lid4_bewijsOpTijd (erkend : Dag) (bewijs : Option Dag) : Bool :=
  bewijs.any fun b => decide (b ≤ Kalender.jarenLater erkend 1)

/-- Art. 4 lid 2–4: wordt de minderjarige vreemdeling Nederlander? De wet zegt niet op welke dag dat gebeurt als het
bewijs van lid 4 later komt dan de erkenning. -/
@[artikel "4" 2, artikel "4" 3, artikel "4" 4]
def art4_lid2_4_nederlander (geboren : Datum) (verbintenis : Option Verbintenis) : Afstamming → Bool
  | .erkenning op bewijs => !art1_lid1_b_meerderjarig geboren verbintenis op &&
      (art4_lid2_voorZeven geboren op || art4_lid4_bewijsOpTijd op bewijs)
  | .wettiging op => !art1_lid1_b_meerderjarig geboren verbintenis op

/-- Vanaf zeven jaar en zonder bewijs geeft erkenning geen Nederlanderschap; dan rest de optie van art. 6 lid 1 onder c. -/
theorem art4_erkenningZonderBewijs (g : Datum) (v : Option Verbintenis) (op : Dag) (h : oud g 7 op = true) :
    art4_lid2_4_nederlander g v (.erkenning op) = false := by
  simp [art4_lid2_4_nederlander, art4_lid2_voorZeven, art4_lid4_bewijsOpTijd, h]

/-- Art. 4 lid 5: de leden waarbij kinderen van de minderjarige delen. Lid 2 ontbreekt: daar is hij nog geen zeven. -/
@[artikel "4" 5]
def art4_lid5_kinderenDelen (lid : Nat) : Bool := lid == 1 || lid == 3 || lid == 4

/-! ## Art. 5–5c: adoptie -/

/-- Art. 5: adoptie bij rechterlijke uitspraak in het Koninkrijk. -/
@[artikel "5"]
def art5_nederlanderVanaf (geboren : Datum) (verbintenis : Option Verbintenis) (g : Rechtsgang) (inStand : Bool)
    (ouders : List Ouder) : Option Dag :=
  g.verkrijgingsdag.filter fun d => inStand && !art1_lid1_b_meerderjarig geboren verbintenis g.eersteAanleg &&
    ouders.any (·.levendNederlander d)

/-- De eisen aan een buitenlandse adoptie: overeenkomstig het Haags Adoptieverdrag van 1993 (art. 5a), of te erkennen
volgens art. 10:108 of 10:109 BW (art. 5b). -/
@[artikel "5a", artikel "5b"]
inductive Adoptiegrondslag where
  | haagsVerdrag
  | erkenningBW
  deriving DecidableEq, Repr

/-- Een buitenlandse adoptie. -/
@[artikel "5a", artikel "5b"]
structure BuitenlandseAdoptie where
  grondslag : Adoptiegrondslag
  /-- De adoptie voldoet aan het verdrag of aan art. 10:108 of 10:109 BW. -/
  voldoet : Bool
  eersteAanleg : Dag
  krachtVanGewijsde : Option Dag
  /-- De oude familierechtelijke betrekkingen zijn verbroken (sterke adoptie). -/
  verbreektBetrekkingen : Bool
  /-- Lid 2: omzetting door de rechter van een zwakke adoptie, met de plaats van die rechter. -/
  omzetting : Option (Plaats × Rechtsgang) := none
  deriving DecidableEq, Repr

/-- Art. 5a lid 2 en 5b lid 2: omzetting kan bij art. 5a in het hele Koninkrijk, bij art. 5b alleen in Nederland. -/
@[artikel "5a" 2, artikel "5b" 2]
def Adoptiegrondslag.omzettingIn : Adoptiegrondslag → Plaats → Bool
  | .haagsVerdrag, p => p.koninkrijk
  | .erkenningBW, p => p.nederland

/-- De uitspraak in eerste aanleg waarop de minderjarigheid telt, en de dag van verkrijging: bij een sterke adoptie de dag
van kracht van gewijsde (lid 1), bij een zwakke die van de omzetting (lid 2). -/
def BuitenlandseAdoptie.peildagen (a : BuitenlandseAdoptie) : Option (Dag × Dag) :=
  if a.verbreektBetrekkingen then a.krachtVanGewijsde.map (a.eersteAanleg, ·)
  else (a.omzetting.filter fun o => a.grondslag.omzettingIn o.1).bind fun o =>
    o.2.verkrijgingsdag.map (o.2.eersteAanleg, ·)

/-- Art. 5a en 5b: de dag waarop het in het buitenland geadopteerde kind Nederlander wordt. -/
@[artikel "5a", artikel "5b"]
def art5a_5b_nederlanderVanaf (geboren : Datum) (verbintenis : Option Verbintenis) (a : BuitenlandseAdoptie)
    (ouders : List Ouder) : Option Dag :=
  (a.peildagen.filter fun (ea, d) => a.voldoet && !art1_lid1_b_meerderjarig geboren verbintenis ea &&
    ouders.any (·.levendNederlander d)).map (·.2)

vereist BurgerlijkWetboek art "10:108" voor art5a_5b_nederlanderVanaf omdat "art. 5b: erkenning van de adoptie"
vereist BurgerlijkWetboek art "10:109" voor art5a_5b_nederlanderVanaf omdat "art. 5b: erkenning van de adoptie"
vereist BurgerlijkWetboek art "10:111" voor art5a_5b_nederlanderVanaf omdat "art. 5b lid 2: omzetting van een zwakke adoptie"

/-- Een zwakke adoptie zonder omzetting geeft geen Nederlanderschap. -/
theorem art5_zwakkeAdoptie (g : Datum) (v : Option Verbintenis) (a : BuitenlandseAdoptie) (os : List Ouder)
    (h : a.verbreektBetrekkingen = false) (ho : a.omzetting = none) : art5a_5b_nederlanderVanaf g v a os = none := by
  simp [art5a_5b_nederlanderVanaf, BuitenlandseAdoptie.peildagen, h, ho]

/-- Overlijdt de enige Nederlandse ouder tussen de uitspraak en de dag van verkrijging, dan wordt het kind Nederlander bij
vaststelling van het ouderschap (art. 4) en niet bij adoptie (art. 5). -/
theorem art4_art5_overledenOuder :
    let gang : Rechtsgang := { eersteAanleg := Datum.nr ⟨2023, 11, 9⟩ }
    let ouder : Ouder := { bezit := [{ vanaf := Datum.nr ⟨1985, 6, 1⟩ }], overleden := some (Datum.nr ⟨2024, 1, 5⟩) }
    art4_lid1_nederlanderVanaf ⟨2020, 1, 1⟩ none (.nederlands gang) true ouder = some (Datum.nr ⟨2024, 2, 10⟩) ∧
      art5_nederlanderVanaf ⟨2020, 1, 1⟩ none gang true [ouder] = none := by decide +kernel

/-- Art. 5c: het kind van wie door adoptie Nederlander wordt, deelt daarin, zonder verdere eis. -/
@[artikel "5c"]
def art5c_deelt (ouderVerkrijgtDoorAdoptie : Bool) : Bool := ouderVerkrijgtDoorAdoptie

/-! ## Elke eis telt

Verander één getal of voorwaarde, en een stelling hieronder klopt niet meer. -/

/-- **Wie voor zijn zevende wordt erkend, heeft zelf nog geen kinderen**; daarom noemt lid 5 alleen lid 1, 3 en 4. Bij adoptie deelt een kind altijd. -/
theorem art4_lid5_leden (n : Nat) : (art4_lid5_kinderenDelen n = true ↔ n = 1 ∨ n = 3 ∨ n = 4) ∧ art5c_deelt true = true ∧ art5c_deelt false = false := by
  simp [art4_lid5_kinderenDelen, art5c_deelt, or_assoc]

/-- **Op nieuwjaarsdag 1985 begon het nieuwe recht.** Een kind van die dag met een Nederlandse moeder is Nederlander; een kind van een dag eerder valt buiten art. 3. Voor de derde generatie telt dat het zelf hier
woont en in of na april 2003 is geboren. -/
theorem art27_eersteDag : let moeder : Ouder := { bezit := [{ vanaf := Datum.nr ⟨1960, 1, 1⟩ }] }
    [(⟨1984, 12, 31⟩ : Datum), ⟨1985, 1, 1⟩].map (fun d => art3_nederlander d.nr .elders [moeder] []) = [false, true] ∧
      art3_lid3_nederlander (Datum.nr ⟨2026, 1, 1⟩) .elders [⟨.europeesNederland, .europeesNederland⟩] = false ∧
      art3_lid3_nederlander (Datum.nr ⟨2026, 1, 1⟩) .curacao [⟨.europeesNederland, .elders⟩] = false ∧ art3_lid3_nederlander (Datum.nr ⟨2026, 1, 1⟩) .curacao [⟨.aruba, .curacao⟩] = true := by decide +kernel

/-- **Voor zeven jaar is erkennen genoeg, daarna is er een jaar om het vaderschap te bewijzen.** Op de zevende verjaardag begint de strengere regel. Na achttien jaar helpt bewijs niet meer. -/
theorem art4_erkenning_zevenJaar : let d := Datum.nr ⟨2026, 6, 1⟩
    art4_lid2_4_nederlander ⟨2019, 6, 2⟩ none (.erkenning d) = true ∧ art4_lid2_4_nederlander ⟨2019, 6, 1⟩ none (.erkenning d) = false ∧
      art4_lid2_4_nederlander ⟨2019, 6, 1⟩ none (.erkenning d (some (Datum.nr ⟨2027, 6, 1⟩))) = true ∧ art4_lid2_4_nederlander ⟨2019, 6, 1⟩ none (.erkenning d (some (Datum.nr ⟨2027, 6, 2⟩))) = false ∧
      art4_lid2_4_nederlander ⟨2008, 6, 1⟩ none (.erkenning d (some d)) = false ∧ art4_lid2_4_nederlander ⟨2008, 6, 2⟩ none (.wettiging d) = true := by decide +kernel

/-- **Adoptie telt alleen voor een kind**, en alleen als een van de ouders op de dag van verkrijging Nederlander is. Dat geldt voor een adoptie hier en voor een sterke adoptie in het buitenland. -/
theorem art5_alleenMinderjarig : let gang : Rechtsgang := { eersteAanleg := Datum.nr ⟨2023, 11, 9⟩ }
    let buiten : BuitenlandseAdoptie := { grondslag := .haagsVerdrag, voldoet := true, eersteAanleg := Datum.nr ⟨2023, 11, 9⟩, krachtVanGewijsde := some (Datum.nr ⟨2024, 1, 9⟩), verbreektBetrekkingen := true }
    let ouder : Ouder := { bezit := [{ vanaf := Datum.nr ⟨1985, 6, 1⟩ }] }
    art5_nederlanderVanaf ⟨2020, 1, 1⟩ none gang true [ouder] = some (Datum.nr ⟨2024, 2, 10⟩) ∧ art5_nederlanderVanaf ⟨2005, 1, 1⟩ none gang true [ouder] = none ∧ art5_nederlanderVanaf ⟨2020, 1, 1⟩ none gang true [{}] = none ∧
      art5a_5b_nederlanderVanaf ⟨2020, 1, 1⟩ none buiten [ouder] = some (Datum.nr ⟨2024, 1, 9⟩) ∧ art5a_5b_nederlanderVanaf ⟨2005, 1, 1⟩ none buiten [ouder] = none ∧
      art5a_5b_nederlanderVanaf ⟨2020, 1, 1⟩ none { buiten with voldoet := false } [ouder] = none := by decide +kernel

/-- **Hoger beroep zet de klok opnieuw, cassatie stopt haar.** Uitspraak op 9 november 2023, hoger beroep op tijd, uitspraak daarin op 11 juni 2024: dan is het kind Nederlander vanaf 12 september 2024. Volgt daarna op tijd
cassatie, dan op de dag van die uitspraak zelf. -/
theorem verkrijgingsdag_naBeroep : let hb : Rechtsmiddel := ⟨Datum.nr ⟨2024, 1, 15⟩, some (Datum.nr ⟨2024, 6, 11⟩)⟩
    Rechtsgang.verkrijgingsdag { eersteAanleg := Datum.nr ⟨2023, 11, 9⟩, hogerBeroep := some hb } = some (Datum.nr ⟨2024, 9, 12⟩) ∧
      Rechtsgang.verkrijgingsdag { eersteAanleg := Datum.nr ⟨2023, 11, 9⟩, hogerBeroep := some hb, cassatie := some ⟨Datum.nr ⟨2024, 9, 11⟩, some (Datum.nr ⟨2025, 3, 7⟩)⟩ } = some (Datum.nr ⟨2025, 3, 7⟩) ∧
      Rechtsgang.verkrijgingsdag { eersteAanleg := Datum.nr ⟨2023, 11, 9⟩, hogerBeroep := some hb, cassatie := some ⟨Datum.nr ⟨2024, 9, 12⟩, some (Datum.nr ⟨2025, 3, 7⟩)⟩ } = some (Datum.nr ⟨2024, 9, 12⟩) := by
  decide +kernel

/-- **Een vastgestelde vader geeft alleen zijn nationaliteit door aan een kind dat bij de uitspraak minderjarig was**, als hij zelf Nederlander is en de uitspraak in stand blijft. -/
theorem art4_lid1_elkeEis : let u := Vaststellingsuitspraak.buitenlands (Datum.nr ⟨2025, 2, 3⟩) (some (Datum.nr ⟨2025, 6, 2⟩)); let vader : Ouder := { bezit := [{ vanaf := Datum.nr ⟨1990, 1, 1⟩ }] }
    art4_lid1_nederlanderVanaf ⟨2015, 1, 1⟩ none u true vader = some (Datum.nr ⟨2025, 6, 2⟩) ∧ art4_lid1_nederlanderVanaf ⟨2007, 2, 3⟩ none u true vader = none ∧
      art4_lid1_nederlanderVanaf ⟨2015, 1, 1⟩ none u false vader = none ∧ art4_lid1_nederlanderVanaf ⟨2015, 1, 1⟩ none u true {} = none := by decide +kernel

/-- De derde generatie telt vanaf 1 april 2003, die dag inbegrepen (art. 27 lid 2). -/
theorem art27_lid2_eersteDag : [(⟨2003, 3, 31⟩ : Datum), ⟨2003, 4, 1⟩].map (fun d => art3_lid3_nederlander d.nr .curacao [⟨.aruba, .curacao⟩]) = [false, true] := by decide +kernel

end Wetgeving.RijkswetNederlanderschap

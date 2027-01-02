import Wetgeving.Rijk.WetNationaleOmbudsman.H01.Toepassingsbereik
import Wetgeving.Rijk.WetOpenOverheid.H05.Uitzonderingen

/-!
# Wet Nationale ombudsman, art. 12–16: aanvullende regels voor het onderzoek

Bron: BWBR0003372, toestand 2022-07-01. Het onderzoek zelf staat in titel 9.2 van de Awb.
<https://wetten.overheid.nl/BWBR0003372/2022-07-01>
-/

namespace Wetgeving.WetNationaleOmbudsman

/-! ## Samenloop met de Kamer (art. 12) -/

/-- Een verzoekschrift over dezelfde gedraging bij een commissie voor de verzoekschriften van de Eerste of Tweede Kamer of de verenigde vergadering (art. 12). -/
@[artikel "12"]
structure Kamerverzoek where
  inBehandeling : Bool
  /-- De commissie heeft haar conclusie al voorgesteld. -/
  conclusieVoorgesteld : Bool
  /-- Er is een nieuw feit of een nieuwe omstandigheid bekend geworden dat tot een ander oordeel had kunnen leiden. -/
  nieuwFeit : Bool := false
  deriving DecidableEq, Repr

/-- Art. 12: neemt het Kamerverzoek de plicht tot onderzoek weg? -/
@[artikel "12"]
def Kamerverzoek.geenPlicht (k : Kamerverzoek) : Bool := k.inBehandeling || (k.conclusieVoorgesteld && !k.nieuwFeit)

/-- Art. 9:18 lid 3 Awb met art. 1a en 12: wat moet de Nationale ombudsman met een verzoek? -/
@[artikel "1a" 1, artikel "12"]
def onderzoeksplicht (g : Gedraging) (f : Awb.Onbevoegdheidsfeiten) (gronden : List Awb.GeenPlicht) (t : Awb.Verzoektermijn) (ingediend : Dag) (kamer : Option Kamerverzoek) :
    Awb.Onderzoeksplicht :=
  if !g.onderDeWet then .onbevoegd else
    match Awb.onderzoeksplicht f gronden t ingediend with
    | .verplicht => if kamer.any (·.geenPlicht) then .vrij else .verplicht
    | p => p

/-- **Ligt de klacht al bij de Kamer, dan hoeft de ombudsman niet, maar mag hij wel.** Alleen art. 9:22 Awb en art. 1a houden hem tegen. -/
theorem kamer_nooitOnbevoegd (g : Gedraging) (f : Awb.Onbevoegdheidsfeiten) (gr : List Awb.GeenPlicht) (t : Awb.Verzoektermijn) (i : Dag) (k : Option Kamerverzoek) :
    onderzoeksplicht g f gr t i k = .onbevoegd ↔ g.onderDeWet = false ∨ f.bevoegd = false := by
  unfold onderzoeksplicht Awb.onderzoeksplicht
  generalize g.onderDeWet = a, f.bevoegd = b, (gr.any (·.geldt) || t.teLaat i) = c, k.any (·.geenPlicht) = d
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- De regel van art. 12 is die van art. 9:23 onder i Awb, met de Kamer in plaats van de ombudsman: in behandeling of afgedaan, tenzij er iets nieuws is. -/
theorem kamer_alsHerhaling (b n : Bool) : (Kamerverzoek.mk b true n).geenPlicht = (Awb.GeenPlicht.herhaling b n).geldt ∧ (Kamerverzoek.mk false false n).geenPlicht = false := by
  cases b <;> cases n <;> decide

/-! ## Ministers (art. 13 en 14) -/

/-- Art. 13 met art. 9:31 lid 1, derde zin, Awb: kan de ombudsman deze opgeroepene gelasten in persoon te verschijnen? Een minister niet. -/
@[artikel "13"]
def kanInPersoonGelasten (minister opgeroepen : Bool) : Bool := opgeroepen && !minister

/-- Art. 14 met art. 9:34 lid 1 Awb: heeft de ombudsman toegang? `verbodenDoorMinister`: een minister verbiedt de plaats te betreden omdat dat naar zijn oordeel de veiligheid van de staat zou schaden. -/
@[artikel "14"]
def toegang (redelijkerwijsNodig woning toestemmingBewoner verbodenDoorMinister : Bool) : Bool :=
  Awb.art9_34_toegang redelijkerwijsNodig woning toestemmingBewoner && !verbodenDoorMinister

/-- **Een minister kan de deur van een kazerne dichthouden, een burgemeester niet die van zijn stadhuis.** Zonder verbod geldt gewoon art. 9:34 Awb; een woning blijft in elk geval dicht zonder toestemming. -/
theorem toegang_ministerKanWeigeren (n w t : Bool) : toegang n w t true = false ∧ toegang n w t false = Awb.art9_34_toegang n w t ∧ toegang n true false false = false := by
  cases n <;> cases w <;> cases t <;> decide

/-! ## Voorleiden (art. 15) -/

/-- Een persoon die is opgeroepen (art. 15). -/
@[artikel "15"]
structure Opgeroepene where
  minister : Bool := false
  wettelijkOpgeroepen : Bool
  verschenen : Bool
  deriving DecidableEq, Repr

/-- Art. 15: kan de ombudsman bevelen dat de openbare macht deze persoon voor hem brengt? Interpretatiekeuze: een minister niet, omdat art. 13 hem niet verplicht zelf te komen; art. 15 zondert hem niet
uitdrukkelijk uit. -/
@[artikel "13", artikel "15"]
def Opgeroepene.kanVoorleiden (o : Opgeroepene) : Bool := kanInPersoonGelasten o.minister o.wettelijkOpgeroepen && !o.verschenen

/-- **De ombudsman kan een getuige door de politie laten halen, een minister niet.** Een oproep moet er wel zijn geweest. -/
theorem voorleiden_iff (o : Opgeroepene) : o.kanVoorleiden = true ↔ o.wettelijkOpgeroepen = true ∧ o.minister = false ∧ o.verschenen = false := by
  rcases o with ⟨a, b, c⟩; cases a <;> cases b <;> cases c <;> decide

/-! ## Verslag (art. 16) -/

/-- Wie een verslag of tussentijds bericht van de ombudsman kan krijgen (art. 11e en 16). -/
@[artikel "11e" 1, artikel "16" 1, artikel "16" 3]
inductive Ontvanger where
  | statenGeneraal
  | ministers
  /-- Het vertegenwoordigend orgaan (bij een gemeenschappelijke regeling het algemeen bestuur). -/
  | bestuurVan (d : Decentraal)
  /-- Een ander bestuursorgaan of een privaatrechtelijke organisatie. -/
  | anderen
  deriving DecidableEq, Repr

/-- Art. 16 lid 1: wie het jaarverslag krijgt. `behandeld`: de overheden over wier organen de ombudsman verzoekschriften heeft behandeld. -/
@[artikel "16" 1]
def jaarverslagAan (behandeld : List Decentraal) : Ontvanger → Bool
  | .statenGeneraal | .ministers => true
  | .bestuurVan d => behandeld.contains d
  | .anderen => false

/-- Een gegeven dat de ombudsman bij het verslag wil voegen, met wat de Woo ervan vindt. -/
@[artikel "11e" 1, artikel "16" 1]
structure Gegeven where
  soort : WetOpenOverheid.Informatiesoort := .gewoon
  belangen : List WetOpenOverheid.Belang
  deriving DecidableEq, Repr

/-- Art. 11e lid 1 en art. 16 lid 1: gegevens die onder art. 5.1 Woo achterwege blijven,
kunnen alleen vertrouwelijk naar Kamerleden en ministers. -/
@[artikel "11e" 1, artikel "16" 1]
def Gegeven.magNaar (g : Gegeven) (o : Ontvanger) (vertrouwelijk : Bool := false) : Bool :=
  !WetOpenOverheid.art5_1_achterwege g.soort g.belangen ||
    (vertrouwelijk && (o == .statenGeneraal || o == .ministers))

/-- Een gegeven dat de staatsveiligheid raakt kan in een vertrouwelijke bijlage voor de Kamers
en voor ministers. Een openbaar exemplaar of een bijlage voor de gemeenteraad mag het niet bevatten. -/
theorem verslag_vertrouwelijk (d : Decentraal) (w : Bool) :
    let g : Gegeven := { belangen := [⟨.veiligheidStaat, w⟩] }
    g.magNaar .statenGeneraal true = true ∧ g.magNaar .statenGeneraal false = false ∧
    g.magNaar .ministers true = true ∧ g.magNaar .ministers false = false ∧
    g.magNaar (.bestuurVan d) true = false ∧ g.magNaar .anderen true = false ∧
    (Gegeven.mk .gewoon []).magNaar .anderen = true ∧
    jaarverslagAan [] (.bestuurVan d) = false ∧ jaarverslagAan [d] (.bestuurVan d) = true := by
  have h : WetOpenOverheid.art5_1_achterwege .gewoon [⟨.veiligheidStaat, w⟩] = true := by cases w <;> decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, by simp [jaarverslagAan]⟩ <;> simp [Gegeven.magNaar, h]

/-- Art. 11e lid 2 en 16 lid 2: het verslag wordt openbaar gemaakt en is voor iedereen te krijgen. -/
@[artikel "11e" 2, artikel "16" 2]
def verslagOpenbaar (openbaarGemaakt algemeenVerkrijgbaar : Bool) : Bool := openbaarGemaakt && algemeenVerkrijgbaar

/-- Een verslag dat alleen op een plank in het archief ligt, is niet genoeg. -/
theorem verslagOpenbaar_beide (a b : Bool) : verslagOpenbaar a b = true ↔ a = true ∧ b = true := by simp [verslagOpenbaar]

/-- Art. 16 lid 3: kan de ombudsman deze ontvanger dadelijk na een onderzoek inlichten? Zo vaak hij dat voor het orgaan van belang vindt, of het orgaan erom vraagt. Ministers staan er niet bij. -/
@[artikel "16" 3]
def dadelijkInlichten (vanBelang opVerzoek : Bool) : Ontvanger → Bool
  | .statenGeneraal | .bestuurVan _ => vanBelang || opVerzoek
  | .ministers | .anderen => false

end Wetgeving.WetNationaleOmbudsman

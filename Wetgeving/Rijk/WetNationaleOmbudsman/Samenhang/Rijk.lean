import Wetgeving.Rijk.WetNationaleOmbudsman.H02.Substituut
import Wetgeving.Rijk.WetNationaleOmbudsman.H02a.Kinderombudsman
import Wetgeving.Rijk.WetOpDeRechterlijkeOrganisatie.H02.Klachten
import Wetgeving.Rijk.WetOpenOverheid.H02.Reikwijdte

/-!
# De Wet Nationale ombudsman naast de Grondwet, de Awb, de Woo en de Wet op de rechterlijke organisatie
-/

namespace Wetgeving.WetNationaleOmbudsman

/-! ## Grondwet, art. 78a -/

/-- Als wat de Grondwet deze ambtsdrager kent. -/
@[artikel "2" 1, artikel "9" 1]
def Ambtsdrager.volgensGrondwet : Ambtsdrager → Grondwet.OnafhankelijkAmbt
  | .ombudsman => .nationaleOmbudsman
  | .substituut _ => .substituutOmbudsman

/-- Onder welke ontslaggrond van de Grondwet een grond van art. 3 valt. -/
@[artikel "3" 1, artikel "3" 2]
def Ontslaggrond.volgensGrondwet : Ontslaggrond → Grondwet.Ontslaggrond
  | .leeftijd => .leeftijd
  | .eigenVerzoek => .eigenVerzoek
  | .blijvendOngeschikt | .aanvaarding _ | .verliesNederlanderschap | .misdrijf | .insolventie | .vertrouwenGeschaad => .gevalBijDeWet

/-- **Alleen de Kamer die de ombudsman benoemt, kan hem ontslaan, en dat klopt met de Grondwet.** Voor elke grond van art. 3 wijst art. 78a Grondwet dezelfde instantie aan, ook voor een substituut. -/
theorem ontslag_volgensGrondwet (a : Ambtsdrager) (g : Ontslaggrond) (h : g.gaatOp = true) (door : Grondwet.Beslisser) :
    moetOntslaan door [g] = true ↔ Grondwet.ontslagDoor a.volgensGrondwet g.volgensGrondwet = some door := by
  have : moetOntslaan door [g] = (door == .tweedeKamer) := by simp [moetOntslaan, h]
  rw [this]
  cases a <;> cases g <;> cases door <;> simp [Ambtsdrager.volgensGrondwet, Ontslaggrond.volgensGrondwet, Grondwet.ontslagDoor, Grondwet.benoemer]

/-- **De Grondwet wil een termijn, en deze wet geeft haar**: zes jaar, terwijl leden van de Raad van State en de Rekenkamer voor het leven zijn benoemd. Benoemen kan alleen wie de Grondwet aanwijst. -/
theorem benoeming_volgensGrondwet (a : Ambtsdrager) (door : Grondwet.Beslisser) (p : Nat) (l : Option Aanbeveling) (h o : Bool) (hb : benoemingGeldig door p l h o = true) :
    Grondwet.voorHetLeven a.volgensGrondwet = false ∧ Grondwet.voorHetLeven .lidAlgemeneRekenkamer = true ∧ benoemingsduur = 6 ∧ door = Grondwet.benoemer a.volgensGrondwet := by
  have hd : door = .tweedeKamer := by simp only [benoemingGeldig, Bool.and_eq_true, beq_iff_eq] at hb; exact hb.1
  cases a <;> exact ⟨rfl, rfl, rfl, hd⟩

/-- Van wie de gedraging is, in de woorden van art. 78a lid 1 Grondwet. De aanwijzing van andere organen staat in de wet zelf. -/
@[artikel "1a" 1]
def Orgaan.volgensGrondwet : Orgaan → Grondwet.Gedragingsbron
  | .minister => .bestuursorgaanRijk
  | .decentraal _ | .collegeRechtenMens _ | .ander => .anderBestuursorgaan .wet
  | .geenBestuursorgaan => .geenBestuursorgaan

/-- **Alles waarvoor deze wet de ombudsman bevoegd maakt, staat de Grondwet toe.** Onderzoek naar een school of een ziekenhuis past niet in art. 78a lid 1 Grondwet, dat alleen over bestuursorganen gaat; dat is een
"andere taak", die de wet volgens lid 4 mag opdragen. -/
theorem bevoegdheid_volgensGrondwet (g : Gedraging) (h : g.onderDeWet = true) (w : Bool) : Grondwet.art78a_lid1_bevoegd g.orgaan.volgensGrondwet = true ∧
    (BeklaagdeJeugd.rechtspersoon w .onderwijs).klachtMogelijk = true ∧ Grondwet.art78a_lid1_bevoegd .geenBestuursorgaan = false ∧
      (Grondwet.andereTaken .nationaleOmbudsman).toegestaan .wet = true := by
  refine ⟨?_, by cases w <;> decide, rfl, rfl⟩
  cases ho : g.orgaan
  case geenBestuursorgaan => rw [geenBestuursorgaan_nooit g ho] at h; exact absurd h (by decide)
  all_goals rfl

/-- De Grondwet draagt de wetgever op bevoegdheid en werkwijze te regelen; art. 1a lid 1 onder e laat een deel daarvan aan een amvb over, en dat mag. -/
theorem inrichting_volgensGrondwet (g : Gedraging) (h : g.orgaan = .ander) (hp : g.politietaak = false) : (Grondwet.inrichtingCollege .nationaleOmbudsman).nageleefd (some .krachtensWet) = true ∧
    { g with uitgezonderd := true }.onderDeWet = false ∧ { g with uitgezonderd := false }.onderDeWet = true := by
  refine ⟨rfl, ?_, ?_⟩ <;> simp [Gedraging.onderDeWet, Gedraging.onderdelen, h, hp, Orgaan.isDecentraal]

/-! ## Awb, art. 1:1 en 9:17, en Woo, art. 2.2 -/

/-- Art. 1:1 lid 2 onder f Awb noemt de ombudsman en zijn substituten in één adem. -/
@[artikel "2" 1, artikel "9" 1]
def Ambtsdrager.volgensAwb (_ : Ambtsdrager) : Awb.Art1_1_Staatsorgaan := .ombudsman

/-- **Over de ombudsman kun je niet bij de ombudsman klagen, maar je kunt wel zijn stukken opvragen.** Voor de Awb is hij geen bestuursorgaan, dus valt hij niet onder art. 1a; de Woo geldt wel voor hem. -/
theorem ombudsman_nietOverZichzelf (a : Ambtsdrager) (r : WetOpenOverheid.Rol) (o : Awb.Art1_1_Staatsorgaan) (ho : a.volgensAwb = o) :
    let i : Awb.Art1_1_Instantie := .staatsorgaan o
    let g : Gedraging := { orgaan := if Awb.art1_1_bestuursorgaan true true i then .ander else .geenBestuursorgaan }
    g.onderDeWet = false ∧ WetOpenOverheid.art2_2_lid1_genoemd r i = true ∧ WetOpenOverheid.art2_2_vanToepassing true true i r = true := by
  subst ho
  rcases a with _ | (_ | _ | _) <;> cases r <;> decide

/-- **De Nationale ombudsman is de restinstantie van art. 9:17 Awb.** Over een provincie, gemeente, eiland, waterschap of samenwerkingsverband gaat hij als geen andere ombudsman is aangewezen. -/
theorem restinstantie (o : Awb.Ombudsman) (d : Decentraal) : ({ orgaan := .decentraal d, instantie := o } : Gedraging).onderDeWet = true ↔ o = .nationaal := by
  cases o <;> simp [Gedraging.onderDeWet, Gedraging.onderdelen, Orgaan.isDecentraal]

/-- **Een minister moet de ombudsman antwoord geven, maar hoeft niet zelf te komen.** De inlichtingenplicht van art. 9:31 lid 1 Awb geldt ook voor hem; alleen de derde zin, over in persoon verschijnen, niet (art. 13). -/
theorem minister_welInlichtingen : Awb.OmbudsBevraagde.bestuursorgaan.moetVoldoen .inlichtingen false false none = true ∧ kanInPersoonGelasten true true = false ∧ kanInPersoonGelasten false true = true ∧
    kanInPersoonGelasten false false = false := by decide

/-- Art. 9 lid 6 met art. 9:36 Awb: is dit een geldig rapport van deze ambtsdrager? `bepaald`: de ombudsman bepaalde dat ook de substituut rapporten uitbrengt. -/
@[artikel "9" 6]
def rapportGeldig (a : Ambtsdrager) (bepaald : Bool) (r : Awb.Ombudsrapport) : Bool := r.inOrde && (a == .ombudsman || Handeling.rapporteren.doorSubstituut bepaald)

/-- **Ook de Kinderombudsman kan pas een rapport uitbrengen als de Nationale ombudsman dat heeft bepaald.** Hij is voor art. 9 lid 6 een substituut als elke andere. -/
theorem rapport_kinderombudsman (r : Awb.Ombudsrapport) (h : r.inOrde = true) (f : Option Functie) : rapportGeldig (.substituut f) false r = false ∧ rapportGeldig (.substituut f) true r = true ∧
    rapportGeldig .ombudsman false r = true ∧ rapportGeldig .ombudsman true { r with gezonden := false } = false := by
  have h2 : ({ r with gezonden := false } : Awb.Ombudsrapport).inOrde = false := by simp [Awb.Ombudsrapport.inOrde]
  simp [rapportGeldig, h, h2, Handeling.doorSubstituut]

/-! ## Wet op de rechterlijke organisatie, art. 26 lid 7 -/

/-- Een functionaris van een gerecht of parket in de woorden van art. 1 onder d. -/
@[artikel "1"]
def medewerkerVan : WetOpDeRechterlijkeOrganisatie.Functionaris → Medewerker
  | .rechterlijk a => .rechterlijk a
  | .gerechtsambtenaar | .parketambtenaar => .ambtenaar
  | .buitengriffier | .waarnemendGriffierHR | .lekenlid | .procureurGeneraalNietRechterlijk => .ander

/-- **Over de griffie kun je bij de ombudsman klagen, over de rechter niet.** Wat een medewerker van art. 26 lid 7 Wet RO in zijn functie doet, geldt volgens art. 1a lid 2 als een gedraging van het gerechtsbestuur. Een
rechter is geen ambtenaar in de zin van art. 1, en over hem oordeelt de Hoge Raad. -/
theorem gerecht_toegerekend (i : WetOpDeRechterlijkeOrganisatie.Klachtinstantie) (f : WetOpDeRechterlijkeOrganisatie.Functionaris)
    (h : WetOpDeRechterlijkeOrganisatie.ombudsmanBevoegd i f = true) (a : WetOpDeRechterlijkeOrganisatie.Ambt) (ha : a.metRechtspraakBelast = true) :
    toegerekendAan WetOpDeRechterlijkeOrganisatie.Klachtinstantie.gerechtsbestuur (medewerkerVan f) true true = some i ∧
      WetOpDeRechterlijkeOrganisatie.ombudsmanBevoegd i (.rechterlijk a) = false ∧ (medewerkerVan (.rechterlijk a)).isAmbtenaar false = false ∧
        WetOpDeRechterlijkeOrganisatie.onderzoekHogeRaad (.rechterlijk a) = true := by
  have hi : i = .gerechtsbestuur := by
    simp only [WetOpDeRechterlijkeOrganisatie.ombudsmanBevoegd, Bool.and_eq_true, beq_iff_eq] at h; exact h.1
  subst hi
  refine ⟨by simp [toegerekendAan, Medewerker.isAmbtenaar], ?_, ?_, ?_⟩ <;> revert ha <;> cases a <;> decide

/-- **Klaagt iemand over een officier van justitie, dan is de ombudsman aan zet en niet de Hoge Raad.** Dat geldt voor elke rechterlijk ambtenaar die art. 1 onder d noemt. -/
theorem officier_bijOmbudsman (a : WetOpDeRechterlijkeOrganisatie.Ambt) (h : (medewerkerVan (.rechterlijk a)).genoemd = true) :
    WetOpDeRechterlijkeOrganisatie.onderzoekHogeRaad (.rechterlijk a) = false ∧ toegerekendAan Orgaan.minister (medewerkerVan (.rechterlijk a)) false true = some .minister := by
  revert h; cases a <;> decide

end Wetgeving.WetNationaleOmbudsman

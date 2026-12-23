import Basis.Verwijzing
import Wetgeving.Rijk.Gemeentewet.H03.College
import Wetgeving.Rijk.Gemeentewet.H08.AlgemeneBepalingen
import Wetgeving.Rijk.Gemeentewet.H11.Burgemeester

/-!
# Gemeentewet, Titel III hoofdstuk X: de bevoegdheid van het college (art. 160, 168)

Bron: BWBR0005416, toestand 31 januari 2024, geldend op de peildatum 9 februari 2024.
<https://wetten.overheid.nl/BWBR0005416/2024-02-09>

De APV gebruikt dit hoofdstuk zo:

* art. 160 lid 1 onder b maakt het college de uitvoerder van de APV, behalve waar de wet de
  burgemeester aanwijst (art. 174 lid 3); APV 2:10 lid 7, 2:33 en 3:2 volgen die verdeling;
* art. 160 lid 1 onder g (jaarmarkten en marktdagen) noemen APV 2:24 lid 1 c en, als
  "onder h", APV 5:14 lid 2 b, 5:17 lid 2 a en 5:22 lid 2 a;
* art. 168 lid 1 (machtiging van collegeleden) noemt de toelichting bij APV 3:2.
-/

namespace Wetgeving.Gemeentewet

/-! ## Art. 160 lid 1 -/

/-- De onderdelen van art. 160 lid 1 op de peildatum. Er is geen onderdeel h. -/
@[artikel "160"]
inductive Art160_Onderdeel where
  /-- a: het dagelijks bestuur. -/
  | a
  /-- b: beslissingen van de raad voorbereiden en uitvoeren. -/
  | b
  /-- c: regels over de ambtelijke organisatie (behalve de griffie). -/
  | c
  /-- d: privaatrechtelijke rechtshandelingen. -/
  | d
  /-- e: rechtsgedingen en bezwaar- en beroepsprocedures. -/
  | e
  /-- f: de voorbereiding van de civiele verdediging. -/
  | f
  /-- g: jaarmarkten of gewone marktdagen instellen, afschaffen of veranderen. -/
  | g
  deriving DecidableEq, Repr

/-- De letter van een onderdeel. -/
def Art160_Onderdeel.letter : Art160_Onderdeel → Char
  | .a => 'a' | .b => 'b' | .c => 'c' | .d => 'd' | .e => 'e' | .f => 'f' | .g => 'g'

/-- Art. 160 lid 1: de onderdelen in volgorde. -/
@[artikel "160" 1]
def art160_lid1_onderdelen : List Art160_Onderdeel := [.a, .b, .c, .d, .e, .f, .g]

/-- Het onderdeel bij een letter, als het bestaat. -/
@[artikel "160" 1]
def art160_lid1_onderdeel (l : Char) : Option Art160_Onderdeel :=
  art160_lid1_onderdelen.find? (·.letter == l)

/-- Bevinding: APV 5:14 lid 2 b, 5:17 lid 2 a en 5:22 lid 2 a verwijzen naar "artikel 160,
eerste lid, aanhef en onder h". Dat onderdeel bestaat op de peildatum niet; de jaarmarkten
staan onder g. -/
theorem art160_lid1_geenOnderdeelH :
    art160_lid1_onderdeel 'h' = none ∧ art160_lid1_onderdeel 'g' = some .g := by decide

/-- Art. 160 lid 1 aanhef: het college is "in ieder geval bevoegd" tot elk onderdeel. -/
@[artikel "160" 1]
def art160_lid1_orgaan (_ : Art160_Onderdeel) : Orgaan := art34_orgaan

/-- Art. 160 lid 1 onder b: het college voert de beslissingen van de raad uit (dus ook de
verordeningen), tenzij bij of krachtens de wet de burgemeester daarmee is belast. -/
@[artikel "160" 1]
def art160_lid1_b_uitvoerder (wetBelastBurgemeester : Bool) : Orgaan :=
  if wetBelastBurgemeester then .burgemeester else .college

/-- Art. 160 lid 1 onder b met art. 174 lid 3: wie een verordening uitvoert die (mogelijk)
het toezicht van art. 174 lid 1 betreft. -/
@[artikel "160" 1]
def art160_verordeningUitvoerder (o : Art174_Object) : Orgaan :=
  match art174_lid3_uitvoerder o with
  | some g => g
  | none => art160_lid1_b_uitvoerder false

/-- Buiten art. 174 voert het college de verordening uit. -/
theorem art160_buiten174 (o : Art174_Object) (h : art174_lid1_onderToezicht o = false) :
    art160_verordeningUitvoerder o = .college := by
  simp [art160_verordeningUitvoerder, art174_lid3_uitvoerder, h, art160_lid1_b_uitvoerder]

/-- De raad voert nooit zelf een verordening uit. -/
theorem art160_uitvoerderNooitRaad (o : Art174_Object) : art160_verordeningUitvoerder o ≠ .raad := by
  by_cases h : art174_lid1_onderToezicht o = true
  · simp [art160_verordeningUitvoerder, art174_lid3_uitvoerder, h]
  · simp [art160_verordeningUitvoerder, art174_lid3_uitvoerder, h, art160_lid1_b_uitvoerder]

/-- Art. 125 met art. 160 en 174: bij een publiek gebouw of erf legt de burgemeester de last
onder bestuursdwang op. -/
theorem art125_publiekGebouwOfErf (o : Art174_Object)
    (h : art174_lid1_publiekGebouwOfErf o = true) :
    art125_bestuursdwangOrgaan (art160_verordeningUitvoerder o) = .burgemeester := by
  simp [art160_verordeningUitvoerder, art174_lid3_publiekGebouwOfErf o h,
    art125_bestuursdwangOrgaan]

/-- Art. 160 lid 1 onder g: het college stelt jaarmarkten en marktdagen in, schaft ze af of
verandert ze. -/
@[artikel "160" 1]
def art160_lid1_g_marktbesluitOrgaan : Orgaan := art160_lid1_orgaan .g

/-! ## Art. 168: machtiging van collegeleden -/

/-- Art. 168 lid 1: het college kan een of meer leden machtigen tot uitoefening van een of
meer van zijn bevoegdheden, tenzij de regeling waarop de bevoegdheid steunt zich daartegen
verzet. -/
@[artikel "168" 1]
def art168_lid1_machtigingMogelijk {P : Type} (c : Art34_College P) (gemachtigden : List P)
    (regelingVerzetZich : Bool) : Prop :=
  gemachtigden ≠ [] ∧ (∀ g ∈ gemachtigden, g ∈ c.leden) ∧ regelingVerzetZich = false

/-- Art. 168 lid 2: de bevoegdheid wordt uit naam en onder verantwoordelijkheid van het
college uitgeoefend; het besluit is dus een besluit van het college. -/
@[artikel "168" 2]
def art168_lid2_toegerekendAan : Orgaan := .college

/-- De burgemeester kan als collegelid gemachtigd worden. -/
theorem art168_burgemeester {P : Type} (c : Art34_College P) :
    art168_lid1_machtigingMogelijk c [c.burgemeester] false := by
  refine ⟨by simp, ?_, rfl⟩
  intro g hg
  simp only [List.mem_singleton] at hg
  subst hg
  exact art34_voorzitterIsLid c

end Wetgeving.Gemeentewet

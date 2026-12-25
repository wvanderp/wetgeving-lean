import Wetgeving.Rijk.WetInlichtingenEnVeiligheidsdiensten2017.H02.Organisatie
import Wetgeving.Rijk.WetInlichtingenEnVeiligheidsdiensten2017.H03.Communicatie
import Wetgeving.Rijk.WetInlichtingenEnVeiligheidsdiensten2017.H03.Toestemming

/-!
# Wiv 2017, hoofdstuk 9 en 10: Caribisch Nederland, straf- en slotbepalingen (art. 140–145, 167, 169 en 171)

Bron: zie `H01/Begrippen.lean`. De straffen van art. 143 staan in `Samenhang/Strafrecht.lean`; art. 141 en 165 in
`H03/Binnentreden.lean`, art. 157a in `H05/Kennisneming.lean` en art. 170 in `H07/Commissies.lean`. Art. 146–156a, 157 en
159–164 wijzigen andere wetten of deze wet; art. 168 trekt de Wiv 2002 in. Zij zijn uitgewerkt en hebben hier geen regel.
-/

namespace Wetgeving.WetInlichtingenEnVeiligheidsdiensten2017

/-! ## Strafbaar (art. 143 lid 1) -/

/-- Art. 143 lid 1: de leden waarvan overtreding strafbaar is. -/
@[artikel "143" 1]
def art143_leden : List Lid := [(44, 5), (45, 12), (52, 3), (53, 5), (53, 6), (54, 4), (55, 4), (56, 3), (57, 4)]

/-- Het lid dat de aangesprokene verplicht een opdracht uit te voeren; `none`: er is er geen. -/
@[artikel "52" 3, artikel "53" 5, artikel "54" 4, artikel "55" 4, artikel "56" 3, artikel "57" 4]
def Opdracht.plichtlid : Opdracht → Option Lid
  | .technischeGegevens => some (52, 3)
  | .medewerking => some (53, 5)
  | .opgeslagenGegevens => some (54, 4)
  | .verkeersgegevens => some (55, 4)
  | .gebruikersgegevens => some (56, 3)
  | .gebruikersgegevensAchterhalen => none
  | .ontsleutelen => some (57, 4)

/-- **Weigeren is strafbaar precies waar meewerken verplicht is.** Er is geen plicht zonder sanctie en geen sanctie zonder
plicht. -/
theorem art143_volgtPlicht (o : Opdracht) : o.plichtlid.any (art143_leden.contains ·) = o.verplicht false := by cases o <;> decide

/-! ## Caribisch Nederland (art. 140–142) -/

/-- Art. 142 lid 1: aan welke artikelen een aanbieder met een concessie op Bonaire, Sint Eustatius of Saba moet meewerken. -/
@[artikel "140", artikel "142" 1]
def art142_artikelen : List Nat := [47, 48, 52, 53, 54, 55, 56, 57]

/-- Art. 142 lid 2: BZK, Defensie en Economische Zaken samen kunnen in bijzondere gevallen ontheffen. -/
@[artikel "142" 2]
def art142_lid2_ontheven (bijzonderGeval bzk defensie ez : Bool) : Bool := bijzonderGeval && bzk && defensie && ez

/-- Art. 142: moet de aanbieder meewerken? -/
@[artikel "140", artikel "142" 1, artikel "142" 2]
def art142_plicht (bevoegdAanbieder : Bool) (art : Nat) (ontheven : Bool) : Bool :=
  bevoegdAanbieder && art142_artikelen.contains art && !ontheven

/-- Alle plichten van de Europese aanbieder gelden ook daar, maar alleen daar kan een aanbieder worden ontheven. Eén minister
is daarvoor niet genoeg. -/
theorem art142_dezelfdePlichten (o : Opdracht) (l : Lid) (h : o.plichtlid = some l) :
    art142_plicht true l.1 false = true ∧ art142_plicht true l.1 (art142_lid2_ontheven true true true true) = false ∧
      art142_plicht true l.1 (art142_lid2_ontheven true true false true) = true := by
  cases o <;> simp_all [Opdracht.plichtlid] <;> subst h <;> decide

/-! ## Oude diensten (art. 144) -/

/-- Art. 144: wat voor gegevens van opgeheven diensten geldt, zoals de Binnenlandse Veiligheidsdienst. Losse artikelen, en de
hoofdstukken 5 (art. 74–85), 7 (art. 97–134) en 8 (art. 135–139). -/
@[artikel "144"]
def art144_geldt (art : Nat) : Bool :=
  [20, 21, 23, 24, 62, 69, 70].contains art || (74 ≤ art && art ≤ 85) || (97 ≤ art && art ≤ 139)

/-- **Ook een oud BVD-dossier is op te vragen, en over het oude optreden kan worden geklaagd.** De plicht om betrokkenen uit
zichzelf in te lichten (art. 59) geldt niet, en de regels voor het buitenland (art. 64 en 89) staan evenmin op de lijst. -/
theorem art144_bvd : art144_geldt 76 = true ∧ art144_geldt 114 = true ∧ art144_geldt 59 = false ∧ art144_geldt 64 = false ∧
    art144_geldt 89 = false := by decide

/-! ## Bezwaar en beroep (art. 145) -/

/-- Besluiten op grond van deze wet, zoals art. 145 ze indeelt. -/
@[artikel "145" 1, artikel "145" 2]
inductive Wivbesluit where
  /-- Art. 6. -/
  | geintegreerdeAanwijzing
  /-- Art. 15 lid 2. -/
  | aangenomenIdentiteit
  /-- Hoofdstuk 3, 4 of 6, of het verzoek om een analyse of naslag, in het kader van een taak. -/
  | operationeel (d : Dienst) (t : Taak)
  /-- Lid 2: over kosten, op grond van art. 52 lid 5, 53 lid 7, 54 lid 6, 55 lid 6 of 56 lid 6. -/
  | kosten (l : Lid)
  /-- Hoofdstuk 5. -/
  | kennisneming
  /-- Art. 136 lid 2, eerste volzin. -/
  | ontheffingGeheimhouding
  deriving DecidableEq, Repr

/-- Art. 145 lid 1: de onderdelen van art. 8 lid 2 en 10 lid 2 die het noemt. -/
@[artikel "145" 1]
def art145_taken : Dienst → List Char
  | .aivd => ['a', 'c', 'd', 'e', 'f']
  | .mivd => ['a', 'c', 'd', 'e', 'f', 'g']

/-- Art. 145 lid 2: de besluiten over kosten. -/
@[artikel "145" 2]
def art145_kosten : List Lid := [(52, 5), (53, 7), (54, 6), (55, 6), (56, 6)]

/-- Art. 145: geldt het bestuursrecht, met bekendmaking, bezwaar en beroep? -/
@[artikel "145" 1, artikel "145" 2]
def Wivbesluit.awbGeldt : Wivbesluit → Bool
  | .operationeel d t => !(t.onderdeel d).any ((art145_taken d).contains ·)
  | .kosten l => art145_kosten.contains l
  | .kennisneming => true
  | _ => false

/-- **Tegen een tap staat geen beroep open.** Van alles wat een dienst doet, valt alleen het werk voor veiligheidsonderzoeken
onder de Awb. -/
theorem art145_alleenVeiligheidsonderzoek (d : Dienst) (t : Taak) (h : (t.onderdeel d).isSome = true) :
    (Wivbesluit.operationeel d t).awbGeldt = true ↔ t = .veiligheidsonderzoeken := by revert h; cases d <;> cases t <;> decide

/-- Geen enkele inzet waarvoor een bijzondere bevoegdheid mag worden gebruikt, is dus een besluit onder de Awb: waar de
dienst mag tappen, staat geen bezwaar open. -/
theorem art145_nooitBezwaarBijBevoegdheid (d : Dienst) (b : Bevoegdheid) (t : Taak) (hb : b.paragraaf ≠ .openBronnen)
    (h : art28_doelToegestaan d b (.taak t) = true) : (Wivbesluit.operationeel d t).awbGeldt = false := by
  revert h hb; cases d <;> cases t <;> cases b <;> decide

/-! ## Evaluatie, overgang en naam (art. 167, 169, 171 en 172) -/

/-- Art. 167 lid 1 en 2: het zoveelste verslag aan de Staten-Generaal is uiterlijk vijf jaar na het vorige; het eerste vijf
jaar na de inwerkingtreding. -/
@[artikel "167" 1, artikel "167" 2]
def art167_uiterlijk (inwerking : Dag) (verslag : Nat) : Dag := (Termijn.jaren (5 * verslag)).eind inwerking

/-- Er moet elke vijf jaar een verslag zijn, ook vaker dan één geïntegreerde aanwijzing (art. 6: vier jaar) meegaat: tussen
twee verslagen valt altijd een nieuwe aanwijzing. -/
theorem art167_naAanwijzing :
    let start := Datum.nr ⟨2018, 5, 1⟩
    let a : Aanwijzing := ⟨betrokkenMinisters, art3_deelnemers true [], start⟩
    art167_uiterlijk start 1 = Datum.nr ⟨2023, 5, 1⟩ ∧ a.looptOp (art167_uiterlijk start 1) = false := by decide +kernel

/-- Art. 169: regelingen onder de Wiv 2002 en het artikel waarop zij voortaan berusten. -/
@[artikel "169"]
inductive OudeRegeling where
  | aanwijzingOnderwerpen | risicolanden | verkeersgegevens | aanwijzingInstanties
  | rechtspositieCommissie | secretariaat | marechaussee
  deriving DecidableEq, Repr

@[artikel "169"]
def OudeRegeling.nieuweGrondslag : OudeRegeling → Nat
  | .aanwijzingOnderwerpen => 6
  | .risicolanden => 14
  | .verkeersgegevens => 55
  | .aanwijzingInstanties => 67
  | .rechtspositieCommissie => 102
  | .secretariaat => 103
  | .marechaussee => 91

/-- **De marechausseeregeling dekt alleen het werk voor de AIVD.** Zij berust op art. 91; voor de MIVD is de grondslag art.
92, en die staat niet in art. 169. -/
theorem art169_marechaussee (r : OudeRegeling) : r.nieuweGrondslag ≠ 92 ∧ (r.nieuweGrondslag = 91 ↔ r = .marechaussee) := by
  cases r <;> decide

end Wetgeving.WetInlichtingenEnVeiligheidsdiensten2017

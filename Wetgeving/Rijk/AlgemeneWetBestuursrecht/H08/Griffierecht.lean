import Wetgeving.Rijk.AlgemeneWetBestuursrecht.Bijlagen.VerlaagdGriffierecht
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H08.VoorzieningVervolg
import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender

/-!
# Awb, art. 8:41, 8:109 en 8:114: griffierecht in beroep en hoger beroep

Bron: BWBR0005537, toestand 2026-12-17. Met bijlage 3, art. 1. De tarieven van art. 8:41
lid 2 staan in `H08/VoorlopigeVoorziening.lean`.
<https://wetten.overheid.nl/BWBR0005537/2026-12-17>
-/

namespace Wetgeving.Awb

/-- Bijlage 3, art. 1: besluiten met het verlaagde tarief, ongeacht de regeling. Bedragen in euro. -/
@[artikel "1"]
inductive Bijlage3_Art1 where
  /-- a: uitkering bij werkloosheid of ziekte van een ambtenaar als zodanig. -/
  | uitkeringAmbtenaar
  /-- b: uitkering bij blijvende arbeidsongeschiktheid met een vanwege het Rijk verzekerd invaliditeitspensioen, of
  art. P9 Algemene burgerlijke pensioenwet. -/
  | arbeidsongeschiktheid
  /-- c: een bestuurlijke boete. -/
  | boete (bedrag : Nat)
  /-- d: de vaststelling van de kosten van bestuursdwang. -/
  | kostenBestuursdwang (bedrag : Nat)
  deriving DecidableEq, Repr

/-- Bijlage 3, art. 1: boete en kosten tellen tot en met € 340. -/
@[artikel "1"]
def Bijlage3_Art1.verlaagd : Bijlage3_Art1 → Bool
  | .uitkeringAmbtenaar | .arbeidsongeschiktheid => true
  | .boete b | .kostenBestuursdwang b => decide (b ≤ 340)

/-- Art. 8:41 lid 2 en 8:109 lid 1: de tariefgroep van een indiener. -/
@[artikel "8:41" 2, artikel "8:109" 1]
def griffierechtgroep (natuurlijkPersoon : Bool) (soort : Option Bijlage3_Art1) (g : Besluitgrondslag) :
    Griffierechtgroep :=
  if !natuurlijkPersoon then .rechtspersoon
  else if soort.any (·.verlaagd) || g.staatIn bijlage3_art2 then .natuurlijkVerlaagd
  else .natuurlijk

/-- Een kleine boete kost een burger € 54 griffierecht en een bedrijf € 397, dus meer dan de boete kan zijn. -/
example (g : Besluitgrondslag) :
    art8_41_lid2_griffierecht (griffierechtgroep true (some (.boete 340)) g) = 54 ∧
      art8_41_lid2_griffierecht (griffierechtgroep false (some (.boete 340)) g) = 397 := by
  constructor <;> rfl

/-- Art. 8:41 lid 3: bij samenhangende besluiten of meer indieners tegen hetzelfde besluit is één keer griffierecht
verschuldigd: het hoogste bedrag. -/
@[artikel "8:41" 3]
def art8_41_lid3_griffierecht (groepen : List Griffierechtgroep) : Nat :=
  (groepen.map art8_41_lid2_griffierecht).foldr max 0

/-- Procedeert een burger samen met een bedrijf, dan geldt het tarief van het bedrijf. -/
example : art8_41_lid3_griffierecht [.natuurlijk, .rechtspersoon, .natuurlijkVerlaagd] = 397 := by decide

/-- De mededeling van de griffier (art. 8:41 lid 4). -/
@[artikel "8:41" 4]
structure Griffierechtmededeling where
  verzonden : Dag
  bedrag : Nat
  /-- Gewezen op de termijn (lid 5) en op het gevolg van te laat betalen (lid 6). -/
  gewezenOpGevolgen : Bool
  deriving DecidableEq, Repr

/-- Art. 8:41 lid 5: de laatste dag om te betalen: vier weken na verzending van de mededeling. -/
@[artikel "8:41" 5]
def Griffierechtmededeling.uitersteDag (m : Griffierechtmededeling) : Option Dag :=
  AlgemeneTermijnenwet.einddag m.verzonden (.weken 4)

/-- Art. 8:41 lid 6: het beroep is niet-ontvankelijk wegens het griffierecht. `bijgeschreven` is de dag waarop het
bedrag op de rekening stond of ter griffie was gestort; niet de dag van overmaken. `betalingsonmacht`: het is aannemelijk dat de indiener op de laatste
betaaldag niet kon betalen; dan blijft niet-ontvankelijkverklaring achterwege. -/
@[artikel "8:41" 6]
def art8_41_lid6_nietOntvankelijk (m : Griffierechtmededeling) (bijgeschreven : Option Dag) (nietInVerzuim : Bool)
    (betalingsonmacht : Bool := false) : Bool :=
  !(bijgeschreven.any fun d => m.uitersteDag.any fun u => decide (d ≤ u)) && !nietInVerzuim && !betalingsonmacht

/-- **Wie niet kan betalen, houdt toegang tot de rechter.** Bij betalingsonmacht is het beroep niet wegens griffierecht
niet-ontvankelijk, en het verzoek om een voorlopige voorziening ook niet (art. 8:82 lid 3). -/
theorem art8_41_lid6_betalingsonmacht (m : Griffierechtmededeling) (u : Dag) (b : Option Dag) (v : Bool) :
    art8_41_lid6_nietOntvankelijk m b v true = false ∧ art8_82_lid3_nietOntvankelijk u b v true = false := by
  simp [art8_41_lid6_nietOntvankelijk, art8_82_lid3_nietOntvankelijk]

/-- Art. 8:41 lid 7 en 8: griffierecht na intrekking van het beroep. -/
@[artikel "8:41" 7, artikel "8:41" 8]
inductive Griffierechtvergoeding where
  | verplicht
  /-- Het mag, geheel of gedeeltelijk. -/
  | kan
  deriving DecidableEq, Repr

/-- Art. 8:41 lid 7 en 8: het bestuursorgaan moet het griffierecht vergoeden als het beroep is ingetrokken omdat het
geheel of gedeeltelijk aan de indiener tegemoetkwam. Anders kan het. -/
@[artikel "8:41" 7, artikel "8:41" 8]
def art8_41_naIntrekking (wegensTegemoetkoming : Bool) : Griffierechtvergoeding :=
  if wegensTegemoetkoming then .verplicht else .kan

/-! ## Hoger beroep -/

/-- Art. 8:109 lid 1: het griffierecht in hoger beroep, in euro. -/
@[artikel "8:109" 1]
def art8_109_griffierecht : Griffierechtgroep → Nat
  | .natuurlijkVerlaagd => 147
  | .natuurlijk => 297
  | .rechtspersoon => 596

/-- Hoger beroep is in elke groep duurder dan beroep. -/
theorem art8_109_hogerDanBeroep (g : Griffierechtgroep) : art8_41_lid2_griffierecht g < art8_109_griffierecht g := by
  cases g <;> decide

/-- Art. 8:109 lid 2: van een bestuursorgaan wordt alleen griffierecht geheven als de aangevallen uitspraak in stand
blijft. -/
@[artikel "8:109" 2]
def art8_109_lid2_bestuursorgaan (uitspraakBlijftInStand : Bool) : Nat :=
  if uitspraakBlijftInStand then art8_109_griffierecht .rechtspersoon else 0

/-- Wie het griffierecht in hoger beroep teruggeeft (art. 8:114). -/
@[artikel "8:114"]
inductive Griffierechtbetaler where
  | bestuursorgaan
  /-- De griffier, dus de Staat. -/
  | griffier
  deriving DecidableEq, Repr

/-- Art. 8:114 lid 1: bij gehele of gedeeltelijke vernietiging vergoedt het bestuursorgaan, tenzij de rechter bepaalt
dat de griffier terugbetaalt. Bij `none` kan de uitspraak een vergoeding inhouden, maar hoeft dat niet (lid 2). -/
@[artikel "8:114" 1, artikel "8:114" 2]
def art8_114_verplicht (vernietigd doorGriffier : Bool) : Option Griffierechtbetaler :=
  if vernietigd then some (if doorGriffier then .griffier else .bestuursorgaan) else none

end Wetgeving.Awb

import Wetgeving.Rijk.WetAlgemeneRegelsHerindeling.H02.Bevoegdheid

/-!
# Wet algemene regels herindeling, art. 5–12 en 15–20: de voorbereiding

Bron: BWBR0003718, toestand 1 januari 2024.
<https://wetten.overheid.nl/BWBR0003718/2024-01-01>

De procedure van art. 8 geldt bijna overal: art. 7, 9, 12, 15, 16, 17 en 19 verklaren haar (deels) van toepassing.
-/

namespace Wetgeving.WetAlgemeneRegelsHerindeling

open AlgemeneTermijnenwet (einddag)
open Wetgeving.Kalender

/-- Wie de herindeling voorbereidt. -/
@[artikel "5", artikel "7", artikel "12", artikel "15" 1, artikel "19" 1]
inductive Voorbereider where
  | gemeenten | gedeputeerdeStaten
  /-- De commissie uit gedeputeerde staten van de betrokken provincies (art. 15 lid 1). -/
  | commissie
  | minister
  deriving DecidableEq, Repr

/-! ## Wie voorgaat (art. 5 lid 4, 10, 12 lid 2 en 19 lid 2 en 3) -/

/-- Art. 5 lid 4, 10 en 19 lid 2: mag deze voorbereider nog verder, nadat gedeputeerde staten of de minister hebben meegedeeld dat zij aan het
werk zijn? Lezing: art. 19 lid 2 bindt ook de commissie van art. 15, die in de plaats van gedeputeerde staten treedt. -/
@[artikel "5" 4, artikel "10", artikel "19" 2]
def Voorbereider.magVerder (gsGemeld ministerGemeld : Bool) : Voorbereider → Bool
  | .gemeenten => !gsGemeld && !ministerGemeld
  | .gedeputeerdeStaten | .commissie => !ministerGemeld
  | .minister => true

/-- **Het hoogste bestuur dat zich meldt, houdt het dossier.** Meldt de minister zich, dan is hij als enige over; melden alleen gedeputeerde staten
zich, dan vallen de gemeenten af. -/
theorem Voorbereider.hoogsteWint (v : Voorbereider) (gs : Bool) :
    (v.magVerder gs true = true ↔ v = .minister) ∧ (v.magVerder true false = true ↔ v ≠ .gemeenten) := by
  cases v <;> cases gs <;> decide

/-- Art. 12 lid 2 en 19 lid 3: wiens voorbereidingen de minister als zijn eigen kan aanmerken. -/
@[artikel "12" 2, artikel "19" 3]
def Voorbereider.overneembaar : Voorbereider → Bool
  | .gedeputeerdeStaten | .commissie => true
  | _ => false

/-- **Neemt de minister het over, dan is het werk van de provincie bruikbaar en dat van de gemeenten niet.** Allebei moeten zij stoppen. -/
theorem Voorbereider.werkVanGemeentenVerloren :
    gemeenten.magVerder false true = false ∧ gemeenten.overneembaar = false ∧
      gedeputeerdeStaten.magVerder false true = false ∧ gedeputeerdeStaten.overneembaar = true := by decide

/-! ## De termijnen (art. 5 lid 2, 6, 8, 11 en 18) -/

/-- Art. 8 lid 1: het overleg duurt ten hoogste zes maanden. Boven drie maanden verlengt de Algemene termijnenwet niet. -/
@[artikel "8" 1]
def art8_lid1_overlegTot (begin_ : Dag) : Option Dag := einddag begin_ (.maanden 6)

/-- Art. 8 lid 2: het ontwerp komt uiterlijk drie maanden na het overleg. -/
@[artikel "8" 2]
def art8_lid2_ontwerpTot (eindeOverleg : Dag) : Option Dag := einddag eindeOverleg (.maanden 3)

/-- Art. 8 lid 3: de terinzagelegging begint binnen twee weken na ontvangst. -/
@[artikel "8" 3]
def art8_lid3_terInzageVanaf (ontvangen : Dag) : Option Dag := einddag ontvangen (.weken 2)

/-- Art. 5 lid 2 en 8 lid 3: het ontwerp ligt acht weken ter inzage; zo lang kan ieder een zienswijze geven. -/
@[artikel "5" 2, artikel "8" 3]
def terInzageTot (vanaf : Dag) : Option Dag := einddag vanaf (.weken 8)

/-- Art. 8 lid 4, 9 lid 1 onder b, 12 lid 1 onder c, 16 onder b en 19 lid 1 onder c: raden en staten hebben drie maanden voor hun zienswijze. -/
@[artikel "8" 4, artikel "9" 1, artikel "12" 1, artikel "16", artikel "19" 1]
def art8_lid4_zienswijzeTot (ontvangen : Dag) : Option Dag := einddag ontvangen (.maanden 3)

/-- Art. 8 lid 5: de vaststelling volgt uiterlijk vier maanden na die termijn. Art. 12 en 19 verklaren alleen lid 1 tot en met 4 van toepassing op de
minister, en art. 5 noemt geen termijn voor gemeenten. -/
@[artikel "8" 5, artikel "12" 1, artikel "19" 1]
def Voorbereider.vaststellenTot (v : Voorbereider) (eindeZienswijzen : Dag) : Option Dag :=
  match v with
  | .gedeputeerdeStaten | .commissie => einddag eindeZienswijzen (.maanden 4)
  | .gemeenten | .minister => none

/-- Art. 6, 11 en 18: volgt de minister een advies, dan gaat het voorstel binnen vier maanden na ontvangst naar de ministerraad. -/
@[artikel "6", artikel "11", artikel "18"]
def art6_voorstelTot (adviesOntvangen : Dag) : Option Dag := einddag adviesOntvangen (.maanden 4)

/-- Art. 8 lid 1, 2, 4 en 5 achter elkaar: de laatste dag voor de vaststelling, als alles zo lang duurt als het mag en het ontwerp op de dag van de
vaststelling aankomt. -/
@[artikel "8"]
def Voorbereider.uiterlijkKlaar (v : Voorbereider) (begin_ : Dag) : Option Dag :=
  (((art8_lid1_overlegTot begin_).bind art8_lid2_ontwerpTot).bind art8_lid4_zienswijzeTot).bind v.vaststellenTot

/-- **Een provincie heeft hooguit zestien maanden; de minister heeft geen einddatum.** Overleg vanaf 4 januari 2027 leidt uiterlijk op 4 mei 2028 tot
een besluit of advies. Bereidt de minister voor, dan stopt de wet met tellen na de zienswijzen. -/
theorem art8_zestienMaanden :
    (Voorbereider.gedeputeerdeStaten.uiterlijkKlaar (Datum.nr ⟨2027, 1, 4⟩)).map datumVan = some ⟨2028, 5, 4⟩ ∧
      ∀ b, Voorbereider.minister.uiterlijkKlaar b = none := by
  refine ⟨by decide +kernel, fun b => ?_⟩
  unfold Voorbereider.uiterlijkKlaar
  exact Option.bind_eq_none_iff.2 fun _ _ => rfl

/-- **Van het eerste overleg tot een wetsvoorstel in de ministerraad duurt het hooguit twintig maanden.** Na een advies van de provincie komen er vier maanden
voor de minister bij. Daarna, voor het parlement, noemt de wet geen termijn. -/
theorem art6_twintigMaanden :
    ((Voorbereider.gedeputeerdeStaten.uiterlijkKlaar (Datum.nr ⟨2027, 1, 4⟩)).bind art6_voorstelTot).map datumVan = some ⟨2028, 9, 4⟩ := by
  decide +kernel

/-! ## Wie het ontwerp krijgt (art. 5 lid 1, 8 lid 2, 9, 12, 16, 19 en 20) -/

/-- Aan wie het herindelingsontwerp wordt gezonden. -/
@[artikel "8" 2, artikel "9" 2, artikel "20"]
inductive Ontvanger where
  | gemeenteraden | gedeputeerdeStaten
  /-- Provinciale staten van de (andere) betrokken provincies. -/
  | provincialeStaten
  | minister | waterschapsbesturen
  deriving DecidableEq, Repr

/-- De ontvangers van het ontwerp. Art. 9 lid 2 noemt waterschappen bij een grenscorrectie over de provinciegrens, art. 20 bij elk ontwerp van
hoofdstuk III. Art. 12 verklaart alleen art. 8 van overeenkomstige toepassing, niet art. 9. -/
@[artikel "5" 1, artikel "8" 2, artikel "9" 1, artikel "9" 2, artikel "12" 1, artikel "15" 2, artikel "16", artikel "17", artikel "19" 1, artikel "20"]
def Voorbereider.zendtAan : Voorbereider → Onderwerp → List Ontvanger
  | .gemeenten, _ => [.gedeputeerdeStaten]
  | .gedeputeerdeStaten, .grenscorrectie true => [.gemeenteraden, .minister, .provincialeStaten, .waterschapsbesturen]
  | .gedeputeerdeStaten, .provincialeIndeling false _ => [.gemeenteraden, .minister, .provincialeStaten, .waterschapsbesturen]
  | .gedeputeerdeStaten, .provincialeIndeling true _ | .commissie, _ => [.gemeenteraden, .minister, .waterschapsbesturen]
  | .gedeputeerdeStaten, _ => [.gemeenteraden, .minister]
  | .minister, .grenscorrectie true => [.gemeenteraden, .provincialeStaten]
  | .minister, .provincialeIndeling _ _ => [.gemeenteraden, .provincialeStaten, .waterschapsbesturen]
  | .minister, _ => [.gemeenteraden, .gedeputeerdeStaten]

/-- **Bij een correctie van een provinciegrens hoort het waterschap van de provincie wel iets, van de minister niet.** Bij een wijziging van de
provinciale indeling maakt het niet uit wie voorbereidt. -/
theorem waterschapVergeten :
    (Voorbereider.gedeputeerdeStaten.zendtAan (.grenscorrectie true)).contains .waterschapsbesturen = true ∧
      (Voorbereider.minister.zendtAan (.grenscorrectie true)).contains .waterschapsbesturen = false ∧
      ∀ v e n, v ≠ .gemeenten → (Voorbereider.zendtAan v (.provincialeIndeling e n)).contains .waterschapsbesturen = true := by
  refine ⟨by decide, by decide, fun v e n h => ?_⟩
  cases v <;> cases e <;> first | exact absurd rfl h | rfl

end Wetgeving.WetAlgemeneRegelsHerindeling

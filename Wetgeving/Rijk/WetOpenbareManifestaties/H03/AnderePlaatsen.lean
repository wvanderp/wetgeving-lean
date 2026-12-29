import Basis.Verwijzing
import Wetgeving.Rijk.WetOpenbareManifestaties.H01.Begrippen
import Wetgeving.Rijk.WetOpenbareManifestaties.H02.Bevoegdheden

namespace Wetgeving.WetOpenbareManifestaties

/-- Wom art. 8 lid 1: het bereik van de regeling voor vergaderingen en betogingen
die publiek toegankelijk zijn en plaatsvinden op een andere dan openbare plaats. -/
@[artikel "8" 1]
def art8_lid1_bereik (openbarePlaats publiekToegankelijk : Bool) (soort : Manifestatie) : Bool :=
  !openbarePlaats && publiekToegankelijk && (decide (soort = .vergadering) || decide (soort = .betoging))

/-- Wom art. 8 lid 1: gronden voor een opdracht tot beëindiging en uiteengaan. -/
@[artikel "8" 1]
def art8_lid1_grondVoorBeëindiging (openbarePlaats publiekToegankelijk : Bool)
    (soort : Manifestatie) (b : Art2_Belangen) : Bool :=
  art8_lid1_bereik openbarePlaats publiekToegankelijk soort && (b.gezondheid || b.wanordelijkheden)

/-- Wom art. 8 lid 2: de burgemeester en door hem aangewezen personen hebben toegang
tot de in lid 1 bedoelde vergaderingen en betogingen. -/
@[artikel "8" 2]
def art8_lid2_heeftToegang (openbarePlaats publiekToegankelijk burgemeesterOfAangewezen : Bool)
    (soort : Manifestatie) : Bool :=
  art8_lid1_bereik openbarePlaats publiekToegankelijk soort && burgemeesterOfAangewezen

example : art2_belangVordertMaatregel { verkeer := true } = true ∧
    art8_lid1_grondVoorBeëindiging false true .betoging { verkeer := true } = false := by
  decide

/-- Wom art. 7 en 8 vullen elkaar aan: hinder voor het verkeer is op een openbare plaats grond om een betoging of vergadering te
beëindigen, elders niet. Voor de andere belangen van art. 2 maakt de plaats niet uit. -/
theorem art7_art8_alleenVerkeerVerschilt (soort : Manifestatie) (b : Art2_Belangen)
    (hs : soort = .vergadering ∨ soort = .betoging) :
    art7_grondVoorBeëindiging true false false false b =
      (art8_lid1_grondVoorBeëindiging false true soort b || b.verkeer) := by
  rcases b with ⟨g, v, w⟩
  rcases hs with rfl | rfl <;> cases g <;> cases v <;> cases w <;> decide

/-- Art. 7 en art. 8 gelden nooit tegelijk: de plaats is openbaar of niet. -/
theorem art7_art8_sluitenUit (o k v s p : Bool) (soort : Manifestatie) (b : Art2_Belangen)
    (h : art7_grondVoorBeëindiging o k v s b = true) :
    art8_lid1_grondVoorBeëindiging o p soort b = false := by
  cases o <;> simp_all [art7_grondVoorBeëindiging, art8_lid1_grondVoorBeëindiging, art8_lid1_bereik]

/-- Wom art. 8 leden 1 en 2: de burgemeester mag naar binnen zonder dat er al een grond is om te beëindigen, maar niet bij een
besloten vergadering of een godsdienstige samenkomst. -/
theorem art8_lid2_toegangZonderGrond (o : Bool) (soort : Manifestatie) :
    art8_lid2_heeftToegang false true true .vergadering = true ∧
      art8_lid1_grondVoorBeëindiging false true .vergadering {} = false ∧
      art8_lid2_heeftToegang o false true soort = false ∧
      art8_lid2_heeftToegang o true true .godsdienstigeOfLevensbeschouwelijkeSamenkomst = false := by
  cases o <;> cases soort <;> decide

end Wetgeving.WetOpenbareManifestaties

module MainExternInImpl
interface {
    function main();
}

// main is not allowed to be extern, even if this is only visible in
// the implementation.
extern function main() = "foo";
